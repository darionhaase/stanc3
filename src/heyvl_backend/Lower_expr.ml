(** Lowering of Stan expressions to C++ *)

open Core
open Middle
open HeyVL

let sanitize_func_name s =
  String.map s ~f:(fun c ->
      match c with 'a' .. 'z' | 'A' .. 'Z' | '_' -> c | _ -> '_')

let stan_domain_qualify ns f =
  if String.is_suffix ~suffix:"functor__" f || String.contains f ':' then
    sanitize_func_name f
  else
    let ns = match ns with `Math -> "math" | `Model -> "model" | `IO -> "io" in
    Fmt.str "__Stan__%s__%s" ns (sanitize_func_name f)

let gen_built_in_name ns f ts =
  let fmt_idx f = function
    | Index.All -> Fmt.string f "index_omni"
    | Single _ -> Fmt.string f "index_uni"
    | Upfrom _ -> Fmt.string f "index_min"
    | Between _ -> Fmt.string f "index_min_max"
    | MultiIndex _ -> Fmt.string f "index_multi" in
  let fmt f = function `Type t -> UnsizedType.pp f t | `Idx i -> fmt_idx f i in
  stan_domain_qualify ns
    (Fmt.str "%s__T__%a" f (Fmt.list ~sep:(Fmt.any "__") fmt) ts)

let fn_renames =
  List.map
    ~f:(fun (k, v) -> (Internal_fun.to_string k, stan_domain_qualify `Math v))
    [ (Internal_fun.FnLength, "size"); (FnNegInf, "negative_infinity")
    ; (FnResizeToMatch, "resize_to_match"); (FnNaN, "double_NaN") ]
  |> String.Map.of_alist_exn

let constraint_to_string = function
  | Transformation.Ordered -> Some "ordered"
  | PositiveOrdered -> Some "positive_ordered"
  | Simplex -> Some "simplex"
  | UnitVector -> Some "unit_vector"
  | SumToZero -> Some "sum_to_zero"
  | CholeskyCorr -> Some "cholesky_factor_corr"
  | CholeskyCov -> Some "cholesky_factor_cov"
  | Correlation -> Some "corr_matrix"
  | Covariance -> Some "cov_matrix"
  | Lower _ -> Some "lb"
  | Upper _ -> Some "ub"
  | LowerUpper _ -> Some "lub"
  | Offset _ | Multiplier _ | OffsetMultiplier _ -> Some "offset_multiplier"
  | StochasticRow -> Some "stochastic_row"
  | StochasticColumn -> Some "stochastic_column"
  | Identity -> None
  | TupleTransformation _ ->
      Common.ICE.internal_compiler_error
        [%message
          "Cannot generate tuple transformation directly; should not be called"]

(* return true if the type of the expression is integer, or real (e.g. not
   complex or a container) *)
let is_scalar e =
  match Expr.Typed.type_of e with UInt | UReal -> true | _ -> false

(** Used to determine if [operator/] should be mdivide_right() or divide() *)
let is_matrix e =
  match Expr.Typed.type_of e with
  | UMatrix | UComplexMatrix -> true
  | _ -> false

let is_row_vector e =
  match Expr.Typed.type_of e with
  | URowVector | UComplexRowVector -> true
  | _ -> false

let first es = List.nth_exn es 0
let second es = List.nth_exn es 1
let default_multiplier = 1
let default_offset = 0

let transform_args = function
  | Transformation.Offset offset -> [offset; Expr.Helpers.int default_multiplier]
  | Multiplier multiplier -> [Expr.Helpers.int default_offset; multiplier]
  | transform -> Transformation.fold (fun args arg -> args @ [arg]) [] transform

let dont_need_range_check = function
  | Index.Single Expr.{pattern= Var id; _} -> not (Utils.is_user_ident id)
  | _ -> false

let rec stantype_prim = function
  | UnsizedType.UInt -> Int
  | UArray t -> stantype_prim t
  | _ -> Real

let rec local_scalar ut ad =
  match (ut, ad) with
  | UnsizedType.UArray t, _ -> local_scalar t ad
  | _, UnsizedType.DataOnly | UInt, AutoDiffable -> stantype_prim ut
  | _, AutoDiffable -> Types.local_scalar
  | _, TupleAD _ ->
      Common.ICE.internal_compiler_error
        [%message
          "Attempting to make a local scalar tuple"
            (ut : UnsizedType.t)
            (ad : UnsizedType.autodifftype)]

let rec lower_type ?(mem_pattern = Mem_pattern.AoS) (t : UnsizedType.t) scalar =
  match t with
  | UInt -> Int
  | UReal -> scalar
  | UComplex -> Types.complex scalar
  | UArray t -> List (lower_type t scalar)
  | UTuple ts -> Tuple (List.map ~f:(fun t -> lower_type t scalar) ts)
  | UVector -> Types.vector ~_mem_pattern:mem_pattern scalar
  | URowVector -> Types.row_vector ~_mem_pattern:mem_pattern scalar
  | UMatrix -> Types.matrix ~_mem_pattern:mem_pattern scalar
  | UComplexVector -> Types.vector (Types.complex scalar)
  | UComplexRowVector -> Types.row_vector (Types.complex scalar)
  | UComplexMatrix -> Types.matrix (Types.complex scalar)
  | UMathLibraryFunction | UFun _ ->
      Common.ICE.internal_compiler_error
        [%message "Function types not implemented"]

let rec lower_unsizedtype_local ?(mem_pattern = Mem_pattern.AoS) adtype ut =
  match (adtype, ut) with
  | UnsizedType.TupleAD ads, UnsizedType.UTuple ts ->
      Tuple (List.map2_exn ~f:(lower_unsizedtype_local ~mem_pattern) ads ts)
  | UnsizedType.TupleAD _, UnsizedType.UArray t ->
      List (lower_unsizedtype_local ~mem_pattern adtype t)
  | _, UnsizedType.UTuple _ | TupleAD _, _ ->
      Common.ICE.internal_compiler_error
        [%message
          "Tuple and Tuple AD type not matching!"
            (ut : UnsizedType.t)
            (adtype : UnsizedType.autodifftype)]
  | _, _ ->
      let s = local_scalar ut adtype in
      lower_type ~mem_pattern ut s

let rec lower_possibly_var_decl adtype ut mem_pattern =
  let var_decl p_ut = lower_unsizedtype_local ~mem_pattern adtype p_ut in
  match (ut, adtype) with
  | UnsizedType.UArray t, _ ->
      List (lower_possibly_var_decl adtype t mem_pattern)
  | ( ( UMatrix | UVector | URowVector | UComplexRowVector | UComplexVector
      | UComplexMatrix )
    , _ ) ->
      var_decl ut
  | (UReal | UInt | UComplex), _ -> lower_unsizedtype_local adtype ut
  | UTuple t_lst, TupleAD ads ->
      Tuple
        (List.map2_exn
           ~f:(fun ad t -> lower_possibly_var_decl ad t mem_pattern)
           ads t_lst)
  | x, ad ->
      Common.ICE.internal_compiler_error
        [%message
          "Cannot lower" (x : UnsizedType.t) (ad : UnsizedType.autodifftype)]

let rec lower_logical_op op e1 e2 =
  (* let prim e = Call ( gen_built_in_name `Math "primitive_value"
     [Expr.Typed.type_of e] , [lower_expr e] ) in *)
  Unary (Parens, Binary (op, lower_expr e1, lower_expr e2))

and lower_binary_op op fn es =
  if is_scalar (first es) && is_scalar (second es) then
    Unary (Parens, Binary (op, lower_expr (first es), lower_expr (second es)))
  else Call (fn, lower_exprs es)

and lower_operator_app op es_in =
  let remove_basic_promotion (e : 'a Expr.t) =
    match e.pattern with Promotion (e, _, _) when is_scalar e -> e | _ -> e
  in
  let es =
    if List.for_all es_in ~f:is_scalar then
      List.map ~f:remove_basic_promotion es_in
    else es_in in
  let built_in f =
    gen_built_in_name `Math f
      (List.map ~f:(fun e -> `Type (Expr.Typed.type_of e)) es) in
  let call_built_in f es = Call (built_in f, lower_exprs es) in
  match op with
  | Operator.Plus -> lower_binary_op Add (built_in "add") es
  | PMinus ->
      let e = first es in
      if is_scalar e then (* PMinus e -> (0-e) *)
        let t =
          match Expr.Typed.type_of e with
          | UInt -> `Int
          | UReal -> `Real
          | _ ->
              Common.ICE.internal_compiler_error [%message "Unreachable case"]
        in
        Expressions.negate t @@ lower_expr e
      else call_built_in "minus" [e]
  | PPlus -> lower_expr (first es)
  | Transpose ->
      let e = first es in
      if is_scalar e then lower_expr e else call_built_in "transpose" [e]
  | PNot -> call_built_in "logical_negation" [first es]
  | Minus -> lower_binary_op Sub (built_in "subtract") es
  | Times -> lower_binary_op Mul (built_in "multiply") es
  | Divide | IntDivide ->
      (* XXX: This conditional is probably a sign that we need to rethink how we
         store Operators in the MIR *)
      if
        is_matrix (second es)
        && (is_matrix (first es) || is_row_vector (first es))
      then call_built_in "mdivide_right" es
      else
        let f e = UnsizedType.(Expr.Typed.type_of e = UInt) in
        (* NB: Not stripping promotions due to semantics of int / int *)
        let es' =
          if List.for_all ~f es && not (List.for_all ~f es_in) then es_in
          else es in
        lower_binary_op Div "divide" es'
  | Modulo -> call_built_in "modulus" es
  | LDivide -> call_built_in "mdivide_left" es
  | And | Or ->
      Common.ICE.internal_compiler_error
        [%message "And/Or should have been converted to an expression"]
  | EltTimes -> lower_binary_op Mul (built_in "elt_multiply") es
  | EltDivide -> lower_binary_op Div (built_in "elt_divide") es
  | Pow -> call_built_in "pow" es
  | EltPow -> call_built_in "pow" es
  | Equals -> call_built_in "logical_eq" es
  | NEquals -> call_built_in "logical_neq" es
  | Less -> call_built_in "logical_lt" es
  | Leq -> call_built_in "logical_lte" es
  | Greater -> call_built_in "logical_gt" es
  | Geq -> call_built_in "logical_gte" es

and lower_misc_special_math_app (f : string) (_mem_pattern : Mem_pattern.t)
    (_ret_type : UnsizedType.returntype option) =
  match f with
  | "target" ->
      Common.ICE.internal_compiler_error
        [%message "Expressions depending on 'target' are not supported."]
  | "rep_matrix" | "rep_vector" | "rep_row_vector" | "append_row" | "append_col"
    ->
      (* CPP backend has some special treatment here. TODO: do this as well? *)
      None
  | _ -> None

and lower_functionals _fname _suffix es _mem_pattern =
  let contains_hof_vars = function
    | {Expr.pattern= Var _; meta= {Expr.Typed.Meta.type_= UFun _; _}} -> true
    | _ -> false in
  let is_hof_call = List.exists ~f:contains_hof_vars es in
  if is_hof_call then
    Common.ICE.internal_compiler_error
      [%message "Currently, Higher Order Functions are not supported."]
  else None

and lower_fun_app suffix fname es mem_pattern
    (ret_type : UnsizedType.returntype option) =
  let fname = Option.value (Map.find fn_renames fname) ~default:fname in
  let fname =
    (* Handle systematic renaming of math's constrain and free functions *)
    match String.rsplit2 fname ~on:'_' with
    | Some (f, "jacobian") -> f ^ "_constrain"
    | Some (f, "unconstrain") -> f ^ "_free"
    | _ -> fname in
  let special_options =
    [ Option.map ~f:lower_operator_app (Operator.of_string_opt fname)
    ; lower_misc_special_math_app fname mem_pattern ret_type
    ; lower_functionals fname suffix es mem_pattern ]
    |> List.filter_opt |> List.hd in
  match special_options with
  | Some s -> s es
  | None ->
      Call
        ( gen_built_in_name `Math fname
            (List.map ~f:(fun e -> `Type (Expr.Typed.type_of e)) es)
        , lower_exprs es )

and lower_compiler_internal ad ut f _es =
  match f with
  (* | Internal_fun.FnMakeArray -> let ut = match ut with | UnsizedType.UArray
     ut -> ut | _ -> Common.ICE.internal_compiler_error [%message "Array literal
     must have array type but found " (ut : UnsizedType.t)] in
     Exprs.std_vector_init_expr (lower_unsizedtype_local ad ut) (lower_exprs es)
     | FnMakeRowVec -> ( match ut with | UnsizedType.URowVector -> let st =
     local_scalar ut (promote_adtype es) in vector_literal st es | UMatrix ->
     fun_call "stan::math::to_matrix" [ std_vector_init_expr
     (lower_unsizedtype_local ad URowVector) (lower_exprs es) ] |
     UComplexRowVector -> let st = Types.complex (local_scalar ut
     (promote_adtype es)) in vector_literal st es | UComplexMatrix -> fun_call
     "stan::math::to_matrix" [ std_vector_init_expr (lower_unsizedtype_local ad
     UComplexRowVector) (lower_exprs es) ] | _ ->
     Common.ICE.internal_compiler_error [%message "Unexpected type for row
     vector literal" (ut : UnsizedType.t)]) | FnReadData -> read_data ut es |
     FnReadDeserializer -> deserializer.@<>(( "read" , [lower_unsizedtype_local
     AutoDiffable ut] , lower_exprs es )) *)
  | Internal_fun.FnReadParam {constrain; dims; mem_pattern= _mem_pattern} -> (
      let constrain_opt = constraint_to_string constrain in
      match constrain_opt with
      | None ->
          Call (gen_built_in_name `IO "in__read" [`Type ut], lower_exprs dims)
      | Some constraint_string ->
          let constraint_args = transform_args constrain in
          (* let lp = Expr.{pattern= Var "lp__"; meta= Expr.Typed.Meta.empty} in *)
          (* let args = constraint_args @ [lp] @ dims in *)
          let args = constraint_args @ dims in
          Call
            ( gen_built_in_name `IO
                ("in__read_constrain_" ^ constraint_string)
                [`Type ut]
              (* [ut; UnsizedType.t TemplateType "jacobian__"] *)
            , lower_exprs args ))
  (* | FnDeepCopy -> lower_fun_app Fun_kind.FnPlain "stan::model::deep_copy" es
     Mem_pattern.AoS (Some UnsizedType.Void) | FnMakeTuple -> fun_call
     "std::forward_as_tuple" (lower_exprs es) *)
  | _ ->
      Common.ICE.internal_compiler_error
        [%message
          "Unsupported compiler internal call"
            (f : Expr.Typed.t Internal_fun.t)
            (ut : UnsizedType.t)
            (ad : UnsizedType.autodifftype)]
(* lower_fun_app FnPlain (Internal_fun.to_string f) es Mem_pattern.AoS (Some
   UnsizedType.Void) *)

and lower_index =
  let call_built_in f es =
    Call
      ( gen_built_in_name `Model f
          (List.map ~f:(fun e -> `Type (Expr.Typed.type_of e)) es)
      , lower_exprs es ) in
  function
  | Index.All -> call_built_in "index_omni" []
  | Single e -> call_built_in "index_uni" [e]
  | Upfrom e -> call_built_in "index_min" [e]
  | Between (e_low, e_high) -> call_built_in "index_min_max" [e_low; e_high]
  | MultiIndex e -> call_built_in "index_multi" [e]

and lower_indexed e indices _pretty =
  Call
    ( gen_built_in_name `Model "rvalue"
        ([`Type (Expr.Typed.type_of e)] @ List.map ~f:(fun i -> `Idx i) indices)
    , [lower_expr e] (* ; Expressions.literal_string pretty *)
      @ List.map ~f:lower_index indices )

and lower_indexed_simple (e : expression) idcs =
  let idx_minus_one = function
    | Index.Single e -> Expressions.minus_one e
    | MultiIndex e | Between (e, _) | Upfrom e ->
        Common.ICE.internal_compiler_error
          [%message
            "No non-Single indices allowed"
              (e : expression)
              (idcs : Expr.Typed.t Index.t list)]
    | All ->
        Common.ICE.internal_compiler_error
          [%message
            "No non-Single indices allowed"
              (e : expression)
              (idcs : Expr.Typed.t Index.t list)] in
  List.fold idcs ~init:e ~f:(fun e id ->
      Call ("select", [e; idx_minus_one (Index.map lower_expr id)]))

and lower_expr (Expr.{pattern; meta; _} as e : Expr.Typed.t) : HeyVL.expression
    =
  match pattern with
  | Var s -> Variable s
  | Lit (Str, s) -> Expressions.literal_string s
  | Lit (Imaginary, s) ->
      Call
        ( stan_domain_qualify `Math "to_complex"
        , [Literal (Float 0.0); Literal (Float (float_of_string s))] )
  | Lit (((Real | Int) as typ), s) -> (
      let convert typ to_num is_neg abs to_lit s =
        let x = to_num s in
        if is_neg x then Expressions.negate typ @@ Literal (to_lit (abs x))
        else Literal (to_lit x) in
      match typ with
      | Int ->
          convert `Int int_of_string Int.is_negative Int.abs (fun x -> UInt x) s
      | Real ->
          convert `Real float_of_string Float.is_negative Float.abs
            (fun x -> Float x)
            s
      | _ -> Common.ICE.internal_compiler_error [%message "Unreachable case"])
  | Promotion (expr, UReal, UnsizedType.DataOnly) when is_scalar expr ->
      (* TODO: CPP backend has cast to double here: 'this can be important for
         e.g. templated function calls where we might generate an incorrect
         specification for int *)
      lower_expr expr
  | Promotion (expr, UComplex, DataOnly) when is_scalar expr ->
      (* CPP: this is in principle a little better than promote_scalar since it
         is constexpr *)
      Call
        ( stan_domain_qualify `Math "to_complex"
        , [lower_expr expr; Literal (Float 0.0)] )
  (* | Promotion (expr, ut, ad) -> templated_fun_call
     "stan::math::promote_scalar" [lower_unsizedtype_local ad ut] [lower_expr
     expr] *)
  | EAnd (e1, e2) -> lower_logical_op And e1 e2
  | EOr (e1, e2) -> lower_logical_op Or e1 e2
  | TernaryIf (ec, et, ef) ->
      let maybe_eval (e : Expr.Typed.t) =
        if UnsizedType.is_eigen_type e.meta.type_ then
          Call (stan_domain_qualify `Math "eval", [lower_expr e])
        else lower_expr e in
      Ite (maybe_eval ec, maybe_eval et, maybe_eval ef)
  (* | FunApp ( StanLib (op, _, _) , [ { meta= {type_= URowVector; _} ; pattern=
     FunApp (CompilerInternal FnMakeRowVec, es) } ] ) when Operator.(Some
     Transpose = of_string_opt op) -> let st = local_scalar UVector
     (promote_adtype es) in vector_literal ~column:true st es | FunApp ( StanLib
     (op, _, _) , [ { meta= {type_= UComplexRowVector; _} ; pattern= FunApp
     (CompilerInternal FnMakeRowVec, es) } ] ) when Operator.(Some Transpose =
     of_string_opt op) -> let st = Types.complex (local_scalar UComplexVector
     (promote_adtype es)) in vector_literal ~column:true st es *)
  | FunApp (CompilerInternal f, es) ->
      lower_compiler_internal meta.adlevel meta.type_ f es
  | FunApp (StanLib (f, suffix, mem_pattern), es) ->
      let ret_type = Some (UnsizedType.ReturnType meta.type_) in
      lower_fun_app suffix f es mem_pattern ret_type
  (* | FunApp (UserDefined (f, suffix), es) -> lower_user_defined_fun f suffix
     es *)
  | Indexed (e, []) -> lower_expr e
  | Indexed (e, idx) -> (
      match e.pattern with
      | FunApp (CompilerInternal FnReadData, _) ->
          lower_indexed_simple (lower_expr e) idx
      | _
        when List.for_all ~f:dont_need_range_check idx
             && not (UnsizedType.is_indexing_matrix (Expr.Typed.type_of e, idx))
        ->
          lower_indexed_simple (lower_expr e) idx
      | _ -> lower_indexed e idx (Fmt.to_to_string Expr.Typed.pp e))
  (* | TupleProjection (t, ix) -> tuple_get (ix - 1) (lower_expr t) *)
  | _ ->
      Literal
        (String (Fmt.str "<UNSUPPORTED> @[<v2>%a@] </UNSUPPORTED>" Expr.pp e))

and lower_exprs = List.map ~f:lower_expr
