(** Lowering of Stan statements to C++ *)

open Core
open Core.Poly
open Middle
open HeyVL
open Lower_expr

let comment_loc ({numbering_state; _} : Context.context) Stmt.{pattern; meta} =
  match pattern with
  | Block _ | SList _
   |Decl {initialize= Default | Uninit; _}
   |Skip | Break | Continue ->
      []
  | _ -> (
      let location_num = meta in
      if location_num = Stan_math_backend.Numbering.no_span_num then []
      else
        match
          Stan_math_backend.Numbering.get_loc_span numbering_state location_num
        with
        | Some l -> [SingleLineComment (Fmt.str "current_statement__: %s" l)]
        | None ->
            [SingleLineComment (Fmt.str "current_statement__: %d" location_num)]
      )

let gen_fresh_var (name : string) (id_var : string) =
  Common.Gensym.generate ~prefix:("_fresh_" ^ name ^ "_" ^ id_var ^ "_") ()

let lower_st st adtype =
  lower_unsizedtype_local adtype (SizedType.to_unsized st)

(** Code generation for the right hand side of expressions to initialize
    objects. For scalar types this sets the value to 0/0 (CPP sets to NaN) and
    for containers initializes the memory. *)
let rec initialize_value st (adtype : UnsizedType.autodifftype) =
  let type_constant_fn typ = "__" ^ Types.as_fn_string typ ^ "__Constant" in
  let init_nan =
    (* NB: Never used by TupleAD directly *)
    if adtype = UnsizedType.DataOnly then Expressions.quiet_nan
    else Variable "DUMMY_VAR__" in
  match (adtype, st) with
  | UnsizedType.(DataOnly | AutoDiffable), SizedType.SInt -> Expressions.int_min
  | (DataOnly | AutoDiffable), SReal -> init_nan
  | (DataOnly | AutoDiffable), SComplex ->
      let _complex =
        Types.complex (local_scalar (SizedType.to_unsized st) adtype) in
      Call (stan_domain_qualify `Math "to_complex", [init_nan; init_nan])
  | (DataOnly | AutoDiffable), SComplexVector size
   |(DataOnly | AutoDiffable), SComplexRowVector size ->
      let vec = lower_st st adtype in
      Call
        ( type_constant_fn vec
        , [lower_expr size; initialize_value SComplex adtype] )
  | DataOnly, SVector (_, size)
   |DataOnly, SRowVector (_, size)
   |AutoDiffable, SVector (AoS, size)
   |AutoDiffable, SRowVector (AoS, size) ->
      let vec = lower_st st adtype in
      Call (type_constant_fn vec, [lower_expr size; init_nan])
  | DataOnly, SMatrix (_, d1, d2) | AutoDiffable, SMatrix (AoS, d1, d2) ->
      let mat = lower_st st adtype in
      Call (type_constant_fn mat, [lower_expr d1; lower_expr d2; init_nan])
  | (DataOnly | AutoDiffable), SComplexMatrix (d1, d2) ->
      let mat = lower_st st adtype in
      Call
        ( type_constant_fn mat
        , [lower_expr d1; lower_expr d2; initialize_value SComplex adtype] )
  | AutoDiffable, SVector (SoA, size) ->
      let var_vec =
        lower_possibly_var_decl adtype (SizedType.to_unsized st) SoA in
      Call
        ( type_constant_fn var_vec
        , [initialize_value (SVector (AoS, size)) DataOnly] )
  | AutoDiffable, SRowVector (SoA, size) ->
      let var_row_vec =
        lower_possibly_var_decl adtype (SizedType.to_unsized st) SoA in
      Call
        ( type_constant_fn var_row_vec
        , [initialize_value (SRowVector (AoS, size)) DataOnly] )
  | AutoDiffable, SMatrix (SoA, d1, d2) ->
      let var_mat =
        lower_possibly_var_decl adtype (SizedType.to_unsized st) SoA in
      Call
        ( type_constant_fn var_mat
        , [initialize_value (SMatrix (AoS, d1, d2)) DataOnly] )
  | DataOnly, SArray (t, d) ->
      let arr = lower_st st adtype in
      Call (type_constant_fn arr, [lower_expr d; initialize_value t adtype])
  | (AutoDiffable | TupleAD _), SArray (t, d) ->
      let var_arr =
        lower_possibly_var_decl adtype (SizedType.to_unsized st)
          (SizedType.get_mem_pattern t) in
      Call (type_constant_fn var_arr, [lower_expr d; initialize_value t adtype])
  | TupleAD ads, STuple subts ->
      let tupl = lower_st st adtype in
      Call (type_constant_fn tupl, List.map2_exn ~f:initialize_value subts ads)
  | _, STuple _ | TupleAD _, _ ->
      Common.ICE.internal_compiler_error
        [%message
          "Mismatch between Tuple type and\n   Tuple AD in code gen"
            (st : Expr.Typed.t SizedType.t)
            (adtype : UnsizedType.autodifftype)]

(** Initialize an object of a given size.*)
let lower_assign_sized st adtype (initialize : 'a Stmt.Pattern.decl_init) =
  match initialize with
  | Assign e -> Some (lower_expr e)
  | Default -> Some (initialize_value st adtype)
  | Uninit -> None

let lower_unsized_decl name ut adtype =
  let type_ =
    match Stan_math_backend.Transform_Mir.is_opencl_var name with
    | false -> lower_unsizedtype_local adtype ut
    | true ->
        Common.ICE.internal_compiler_error
          [%message "OpenCL variables not supported."] in
  ({typ= type_; name}, None)

let lower_possibly_opencl_decl name st adtype
    (_initialize : 'a Stmt.Pattern.decl_init) =
  let ut = SizedType.to_unsized st in
  let mem_pattern = SizedType.get_mem_pattern st in
  match Stan_math_backend.Transform_Mir.is_opencl_var name with
  | false -> lower_possibly_var_decl adtype ut mem_pattern
  | true ->
      Common.ICE.internal_compiler_error
        [%message "OpenCL variables not supported."]

let lower_sized_decl name st adtype initialize =
  let type_ = lower_possibly_opencl_decl name st adtype initialize in
  let init = lower_assign_sized st adtype initialize in
  ({typ= type_; name}, init)

let lower_decl vident pst adtype initialize =
  match pst with
  | Type.Sized st -> lower_sized_decl vident st adtype initialize
  | Unsized ut -> lower_unsized_decl vident ut adtype

let lower_bool_expr expr =
  match Expr.Typed.type_of expr with
  | UReal -> Binary (Ne, lower_expr expr, Literal (UInt 0))
  | _ -> lower_expr expr

let handle_sampling_assignment ({settings; _} : Context.context) ident typ
    Expr.{pattern; _} =
  match pattern with
  | FunApp (CompilerInternal (FnReadParam {constrain; _}), []) -> (
      match constrain with
      | LowerUpper (lb, ub) ->
          (* Following the paper https://doi.org/10.1145/3720429, Batz et al.
             "Foundations for Deductive Verification of Continuous Probabilistic
             Programs: From Lebesgue to Riemann and Back" *)
          let discrete_sample_var = gen_fresh_var "sample" ident in
          let sample_var = gen_fresh_var "sample" ident in
          let discretizations = Literal (UInt settings.discretization_count) in
          let lb' = lower_expr lb in
          let ub' = lower_expr ub in
          let delta = Expressions.sub ub' lb' in
          Some
            ( sample_var
            , [ SingleLineComment
                  (Fmt.str "Discretized Sampling (N=%d): %s ~ uniform(%a, %a)"
                     settings.discretization_count ident Expr.Typed.pp lb
                     Expr.Typed.pp ub)
              ; VarDeclaration
                  ( {name= discrete_sample_var; typ= UInt}
                  , Some (Call ("unif", [Literal (UInt 0); discretizations])) )
              ; VarDeclaration ({name= sample_var; typ}, None)
              ; Havoc (Up, [sample_var])
                (* coassume ?!(lb + discrete_sample_var *
                   (delta/discretizations) <= sample_var && sample_var <= lb +
                   (discrete_sample_var+1) * (delta/discretizations) )*)
              ; Assume
                  ( Up
                  , Expressions.(
                      embed @@ not
                      @@ make_and
                           (leq
                              (add lb'
                                 (mul (Variable discrete_sample_var)
                                    (div delta discretizations)))
                              (Variable sample_var))
                           (leq (Variable sample_var)
                              (add lb'
                                 (mul
                                    (plus_one @@ Variable discrete_sample_var)
                                    (div delta discretizations))))) ) ] )
      | _ -> None)
  | _ -> None

let rec lower_statement ctx output_params (Stmt.{pattern; _} as s) :
    statement list =
  let remove_promotions (e : 'a Expr.t) =
    (* assignment handles one level of promotion internally, don't do it
       twice *)
    match e.pattern with
    | Promotion (_, UTuple _, _) -> e
    | Promotion (e, _, _) -> e
    | _ -> e in
  let lower_statement' = lower_statement ctx output_params in
  let location_info =
    match pattern with
    | Block _ | SList _
     |Decl {initialize= Default | Uninit; _}
     |Skip | Break | Continue ->
        []
    | _ -> comment_loc ctx s in
  location_info
  @
  match pattern with
  | Assignment (((_, []) as l), _, e)
    when Expr.Typed.compare (Stmt.Helpers.expr_of_lvalue l ~meta:e.meta) e = 0
    ->
      (* self-assign is a no-op *)
      [ SingleLineComment
          ("self-assignment omitted: " ^ (Fmt.to_to_string Expr.Typed.pp) e) ]
  | Assignment
      ( (LVariable v, [])
      , t
      , ({pattern= FunApp (CompilerInternal (FnReadParam _), _); _} as rhs) )
    -> (
      (* Sampling assignments *)
      match
        handle_sampling_assignment ctx v (lower_type t Types.local_scalar) rhs
      with
      | Some (sample_var, sampling_stmts) ->
          sampling_stmts @ [Assignment ([v], Variable sample_var)]
      | None -> [Assignment ([v], lower_expr rhs)])
  | Assignment
      ( (LVariable v, [])
      , _
      , (( {meta= {Expr.Typed.Meta.type_= UInt | UReal | UComplex; _}; _}
         | {pattern= FunApp (CompilerInternal FnReadData, _); _} ) as rhs) ) ->
      (* Simple assignments *)
      [Assignment ([v], lower_expr rhs)]
  | Assignment (((LVariable lhs_base, lhs_idcs) as lhs), _, rhs) ->
      (* Assignments of arrays, vectors etc. need to use `store()` *)
      let rhs = remove_promotions rhs in
      (* Split up the top-level lvalue to fit in the assign call *)
      (* If the only indexes are omnis, we can just skip them *)
      if Index.every_index_is_all lhs_idcs then
        [Assignment ([lhs_base], lower_expr rhs)]
      else
        let rec store arr idcs value =
          match idcs with
          | [] -> value
          | idx :: idcs ->
              let arr_at_idx = [arr; lower_index idx] in
              Call
                ( "store"
                , arr_at_idx @ [store (Call ("select", arr_at_idx)) idcs value]
                ) in
        [ SingleLineComment
            ("assigning  "
            ^ Stmt.Helpers.get_lhs_name lhs
            ^ "  in  "
            ^ (Fmt.to_to_string Stmt.pp) s)
        ; Assignment
            ([lhs_base], store (Variable lhs_base) lhs_idcs (lower_expr rhs)) ]
  | TargetPE e -> [Weigh (Expressions.parens (Call ("exp", [lower_expr e])))]
  (* | JacobianPE e -> let accum = Var "lp_accum__" in [ ConstexprIf (
     TemplateType "jacobian__" , Block (accum.@?("add", [lower_expr e]) |>
     wrap_e) ) ] | NRFunApp (CompilerInternal FnPrint, args) -> let open Cpp.DSL
     in let pstream = Var "pstream__" in let print a = Expression
     (Exprs.fun_call "stan::math::stan_print" [pstream; lower_expr a]) in let
     body = List.map ~f:print args @ [Expression (Deref pstream << [Cpp.Literal
     "std::endl"])] in [Stmts.if_block pstream body] | NRFunApp
     (CompilerInternal FnReject, args) -> [throw_exn "std::domain_error" args] |
     NRFunApp (CompilerInternal FnFatalError, args) -> [throw_exn
     "std::runtime_error" args] | NRFunApp (CompilerInternal (FnCheck {trans;
     var_name; var}), args) -> Option.value_map (check_to_string trans)
     ~default:[] ~f:(fun check_name -> let function_arg = Expr.Helpers.variable
     "function__" in Exprs.fun_call ("stan::math::check_" ^ check_name) ([
     lower_expr function_arg; Exprs.literal_string var_name ; lower_expr var ] @
     List.map ~f:lower_expr args) |> wrap_e) | NRFunApp (CompilerInternal
     (FnWriteParam {unconstrain_opt; var}), _) -> ( let out = Var "out__" in
     match (unconstrain_opt, Option.bind ~f:constraint_to_string
     unconstrain_opt) with (* When the current block or this transformation
     doesn't require unconstraining, use vanilla write *) | None, _ | _, None ->
     out.@?("write", [lower_expr var]) |> wrap_e (* Otherwise, use
     stan::io::serializer's write_free functions *) | Some trans, Some
     unconstrain_string -> let unconstrain_args = transform_args trans in let
     write_fn = "write_free_" ^ unconstrain_string in out.@?(write_fn,
     lower_exprs (unconstrain_args @ [var])) |> wrap_e) | NRFunApp
     (CompilerInternal f, args) -> let fname = trans_math_fn f in Exprs.fun_call
     fname (lower_exprs args) |> wrap_e | NRFunApp (StanLib (fname, _, _), args)
     -> Exprs.fun_call (stan_namespace_qualify fname) (lower_exprs args) |>
     wrap_e | NRFunApp (UserDefined (fname, suffix), args) ->
     lower_user_defined_fun fname suffix args |> wrap_e *)
  | Skip -> []
  | IfElse (cond, ifbranch, elsebranch) ->
      [ IfStmt
          ( lower_bool_expr cond
          , Statements.block (lower_statement' ifbranch)
          , Option.value_map ~default:(Seq [])
              ~f:(Fn.compose Statements.block lower_statement')
              elsebranch ) ]
  | While (cond, body) ->
      [ WhileStmt
          (lower_bool_expr cond, Statements.block (lower_statement' body)) ]
  | For {loopvar; lower; upper; body} ->
      [ Statements.fori loopvar (lower_expr lower) (lower_expr upper)
          (lower_statement' body) ]
  (* | Break -> [Break]
  | Continue -> [Continue] *)
  (* | Return e -> [Return (Option.map ~f:lower_expr e)] *)
  | Block ls -> [Statements.block (lower_statements ctx output_params ls)]
  | SList ls -> lower_statements ctx output_params ls
  | Decl {decl_adtype; decl_id; decl_type; initialize} -> (
      let var_decl, init = lower_decl decl_id decl_type decl_adtype initialize in
      let decl_or_asgn value =
        if List.mem output_params decl_id ~equal:String.equal then
          match value with
          | Some value -> [Assignment ([var_decl.name], value)]
          | None -> []
        else [VarDeclaration (var_decl, value)] in
      let sampling_asgn =
        match initialize with
        | Assign e -> handle_sampling_assignment ctx decl_id var_decl.typ e
        | _ -> None in
      match sampling_asgn with
      | Some (sample_var, sampling_stmts) ->
          sampling_stmts @ decl_or_asgn (Some (Variable sample_var))
      | None -> decl_or_asgn init)
  (* | Profile (name, ls) -> [lower_profile name (lower_statements ls)] *)
  | _ ->
      [Label (Fmt.str "<UNSUPPORTED> @,@[<v2>%a@]@, </UNSUPPORTED>" Stmt.pp s)]

(** let remove_promotions (e : 'a Expr.t) =
    (* assignment handles one level of promotion internally, don't do it
       twice *)
    match e.pattern with
    | Promotion (_, UTuple _, _) -> e
    | Promotion (e, _, _) -> e
    | _ -> e in

  let wrap_e e = [Expression e] in
  let open Cpp.DSL in
  location
  @
  match pattern with
  
  **)

and lower_statements ctx output_params =
  List.concat_map ~f:(lower_statement ctx output_params)
