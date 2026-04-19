open Core
open Core.Poly
open Middle
open HeyVL
open Lower_stmt

let stanc_args_to_print = ref ""

(** Partition output vars into parameters transformed_parameters and
    generated_quantities*)
let partition_output_vars vars =
  List.partition3_map vars ~f:(function
    | id, _, {Program.out_block= Parameters; out_constrained_st= st; _} ->
        `Fst (id, st)
    | id, _, {out_block= TransformedParameters; out_constrained_st= st; _} ->
        `Snd (id, st)
    | id, _, {out_block= GeneratedQuantities; out_constrained_st= st; _} ->
        `Trd (id, st))

let model_compile_info name =
  let version_string = "%%NAME%%3 %%VERSION%%" in
  [ DomainDecl
      { name= "ModelInfo"
      ; body=
          [ Function
              { name= "model_name"
              ; inputs= []
              ; output= String
              ; body= Some (Expressions.literal_string name) }
          ; Function
              { name= "stanc_version"
              ; inputs= []
              ; output= String
              ; body= Some (Expressions.literal_string version_string) }
          ; Function
              { name= "stanc_flags"
              ; inputs= []
              ; output= String
              ; body= Some (Expressions.literal_string !stanc_args_to_print) }
          ] } ]

let lower_model_private _p = []

let gen_data_assumption data_idents Stmt.{pattern; _} =
  match pattern with
  | Decl {decl_id; decl_type; _} when decl_id <> "pos__" -> (
      match decl_type with
      | Sized _st ->
          if Set.mem data_idents decl_id then []
          (* TODO: validate dims*)
          (* validate_dims ~stage:"data initialization" decl_id st *)
            else []
      | Unsized _ -> [])
  | _ -> []

(* let gen_assign_data decl_id st = let lower_placement_new decl_id st = match
   st with | SizedType.SVector (_, d) |SRowVector (_, d) |SComplexVector d
   |SComplexRowVector d -> let data = Var (decl_id ^ "_data__") in [ Expression
   (OperatorNew ( decl_id , Types.eigen_map (lower_st st DataOnly) ,
   [data.@!("data"); lower_expr d] )) ] | SMatrix (_, d1, d2) | SComplexMatrix
   (d1, d2) -> let data = Var (decl_id ^ "_data__") in [ Expression (OperatorNew
   ( decl_id , Types.eigen_map (lower_st st DataOnly) , [data.@!("data");
   lower_expr d1; lower_expr d2] )) ] | _ -> [] in let underlying_variable
   decl_id st = match st with | SizedType.SVector _ | SRowVector _ | SMatrix _ |
   SComplexVector _ |SComplexRowVector _ | SComplexMatrix _ -> decl_id ^
   "_data__" | SInt | SReal | SComplex | SArray _ | STuple _ -> decl_id in
   Cpp.DSL.( underlying_variable decl_id st := initialize_value st
   (UnsizedType.fill_adtype_for_type UnsizedType.DataOnly (SizedType.to_unsized
   st))) :: lower_placement_new decl_id st *)

(* let lower_transform_data numbering_state _data_idents (Stmt.{pattern; _} as
   s) = match pattern with | Decl {decl_id; decl_type; _} when decl_id <>
   "pos__" -> ( match decl_type with | Sized _st -> comment_loc numbering_state
   s @ lower_statement numbering_state s if Set.mem data_idents decl_id then
   validate_dims ~stage:"data initialization" decl_id st @ gen_assign_data
   decl_id st else gen_assign_data decl_id st | Unsized _ -> []) | _ ->
   lower_statement numbering_state s *)

let gen_log_prob ctx Program.{log_prob; input_vars; prepare_data; output_vars; _}
    =
  let inputs =
    input_vars
    |> List.map ~f:(fun (decl_id, _, decl_type) ->
        { typ=
            lower_possibly_opencl_decl decl_id decl_type
              (UnsizedType.fill_adtype_for_type UnsizedType.DataOnly
                 (SizedType.to_unsized decl_type))
              Uninit
        ; name= decl_id }) in
  let output_params, _, _ = partition_output_vars output_vars in
  let outputs =
    output_params
    |> List.map ~f:(fun (decl_id, decl_type) ->
        { typ=
            lower_possibly_opencl_decl decl_id decl_type
              (UnsizedType.fill_adtype_for_type
                 UnsizedType.DataOnly (* TODO: is DataOnly correct here?*)
                 (SizedType.to_unsized decl_type))
              Uninit
        ; name= decl_id }) in
  let data_idents = List.map ~f:fst3 input_vars |> String.Set.of_list in
  let assumptions =
    List.concat_map ~f:(gen_data_assumption data_idents) prepare_data in
  let intro =
    [SingleLineComment "--- BEGIN Transform Data ---"]
    @ [SingleLineComment "(!!) NOT SUPPORTED (!!)"]
    (* TODO: Support transformed data *)
    (* @ List.concat_map
        ~f:(lower_transform_data ctx data_idents)
        prepare_data *)
    @ [SingleLineComment "--- END Transform Data ---"] in
  let outro =
    [SingleLineComment "--- BEGIN Generated Quantities ---"]
    @ [SingleLineComment "(!!) NOT SUPPORTED (!!)"]
    (* TODO: Support generated quantities *)
    (* @ List.concat_map
      ~f:(lower_transform_generated_quantities ctx data_idents)
      generated_quantities *)
    @ [SingleLineComment "--- END Generated Quantities ---"] in
  [ ProcedureDecl
      (make_procedure ~direction:Down ~name:"model" ~inputs ~outputs
         ~spec:assumptions
         ~body:
           (Some
              (Seq
                 (intro
                 @ lower_statements ctx (List.map ~f:fst output_params) log_prob
                 @ outro)))
         ()) ]

let lower_model_public ctx p = gen_log_prob ctx p
let lower_constructor _p = []

let lower_model (ctx : Context.context) ({Program.prog_name; _} as p) :
    HeyVL.program =
  let compile_info = model_compile_info prog_name in
  let private_members = lower_model_private p in
  let public_members = lower_model_public ctx p in
  let constructor = lower_constructor p in
  compile_info @ private_members @ public_members @ constructor

(* if standalone_functions then {definitions= DomainDecl {name= "Arith" ^
   p.prog_name; body= []} :: []} else { definitions= DomainDecl {name=
   Option.value printed_filename ~default:"LO"; body= []} :: [] } *)

let lower_program settings (p : Program.Typed.t) : HeyVL.program =
  let p, numbering_state, _map_rect_calls, _needs_mix_header =
    Stan_math_backend.Numbering.prepare_prog p in
  lower_model {settings; numbering_state} p
