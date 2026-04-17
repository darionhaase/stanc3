open Core

(* Abbreviations *)
type var_ident = string [@@deriving sexp]

let var_ident_wildcard = "_"

type annotation_ident = string [@@deriving sexp]
type label_ident = string [@@deriving sexp]
type proc_ident = string [@@deriving sexp]
type domain_function_ident = string [@@deriving sexp]
type domain_axiom_ident = string [@@deriving sexp]
type domain_ident = string [@@deriving sexp]

(* Types *)
type typ =
  | Bool
  | Int
  | UInt
  | Real
  | UReal
  | EUReal
  | String
  | Tuple of typ list
  | List of typ
  | Custom of domain_ident
[@@deriving sexp]

module Types = struct
  (** Helpers for constructing types *)

  (** HeyVL only supports arbitrary precision scalar **)
  let local_scalar = Real

  let complex s =
    match s with
    | Real -> Custom "Complex"
    | _ ->
        Common.ICE.internal_compiler_error
          [%message "Only real-valued complex numbers are supported." (s : typ)]

  (** A [[]s] *)
  let vector ?(_mem_pattern = Middle.Mem_pattern.AoS) s = List s

  (** An [[]s] *)
  let row_vector ?(_mem_pattern = Middle.Mem_pattern.AoS) s = List s

  (** An [[][]s]] *)
  let matrix ?(_mem_pattern = Middle.Mem_pattern.AoS) s = List (List s)

  let rec as_fn_string = function
    | Bool -> "Bool"
    | Int -> "Int"
    | UInt -> "UInt"
    | Real -> "Real"
    | UReal -> "UReal"
    | EUReal -> "EUReal"
    | String -> "String"
    | Tuple typs ->
        Fmt.str "Tuple%d_%s" (List.length typs)
          (typs |> List.map ~f:as_fn_string |> String.concat ~sep:"_")
    | List t -> "List_" ^ as_fn_string t
    | Custom name -> "Custom_" ^ name
end

(* Literals *)
type literal =
  | Boolean of bool
  | String of string
  (* The numeric literals are assumed to be non-negative *)
  | UInt of int
  | Fraction of int * int
  | Float of float
  | Infinity
[@@deriving sexp]

(* Unary operators *)
type unary_operator = Not | CoNot | Embed | Iverson | Parens [@@deriving sexp]

(* Binary operators *)
type binary_operator =
  | Add
  | Sub
  | Mul
  | Div
  | Mod
  | And
  | Or
  | Eq
  | Lt
  | Leq
  | Ne
  | Geq
  | Gt
  | Inf
  | Sup
  | Impl
  | CoImpl
  | Compare
  | CoCompare
[@@deriving sexp]

(* Quantifiers *)
type quantifier = Inf | Sup | Forall | Exists [@@deriving sexp]

(* Variable declaration *)
type var_decl = {name: var_ident; typ: typ} [@@deriving sexp]

(* Mutual recursive types: Expression and QuantifierAnnotation *)
type expression =
  | Variable of var_ident
  | Literal of literal
  | Call of proc_ident * expression list
  | Ite of expression * expression * expression
  | Unary of unary_operator * expression
  | Binary of binary_operator * expression * expression
  | Quantifier of
      quantifier * var_decl list * quantifier_annotation list * expression
  | Let of var_ident * expression * expression

and quantifier_annotation = Trigger of expression list [@@deriving sexp]

module Expressions = struct
  let parens e = Unary (Parens, e)
  let embed e = Unary (Embed, parens e)
  let not e = Unary (Not, parens e)
  let make_and e1 e2 = Binary (And, parens e1, parens e2)
  let leq e1 e2 = Binary (Leq, parens e1, parens e2)

  (** Turn an OCaml string into a quoted and escaped HeyVL string *)
  let literal_string s = Literal (String (String.escaped s))

  let negate typ x =
    let zero = match typ with `Int -> UInt 0 | `Real -> Float 0.0 in
    Unary (Parens, Binary (Sub, Literal zero, x))

  let minus_one e = Unary (Parens, Binary (Sub, e, Literal (UInt 1)))
  let plus_one e = Unary (Parens, Binary (Add, e, Literal (UInt 1)))
  let add e1 e2 = Binary (Add, parens e1, parens e2)
  let sub e1 e2 = Binary (Sub, parens e1, parens e2)
  let mul e1 e2 = Binary (Mul, parens e1, parens e2)
  let div e1 e2 = Binary (Div, parens e1, parens e2)

  (** Simulate a bounded integer min (off by one, assuming 2s-complement) **)
  let int_min = negate `Int @@ Literal (UInt Int.max_value)

  (** Simulate NaN through 0/0 **)
  let quiet_nan =
    Unary (Parens, Binary (Div, Literal (UInt 0), Literal (UInt 0)))
end

(* Specifications *)
type specification = Requires of expression | Ensures of expression
[@@deriving sexp]

(* Calculus *)
type calculus = string option [@@deriving sexp]

(* Direction *)
type direction = Down | Up [@@deriving sexp]

(* Statements *)
type statement =
  | VarDeclaration of var_decl * expression option
  | Assignment of var_ident list * expression
  | Havoc of direction * var_ident list
  | Assert of direction * expression
  | Assume of direction * expression
  | CompareStmt of direction * expression
  | Negate of direction
  | Validate of direction
  | Tick of expression
  | Weigh of expression
  | Demonic of statement * statement
  | Angelic of statement * statement
  | Additive of statement * statement
  | IfStmt of expression * statement * statement
  | WhileStmt of expression * statement
  | Seq of statement list
  | Annotation of annotation_ident * expression list * statement
  | Label of label_ident
  | SingleLineComment of string
[@@deriving sexp]

module Statements = struct
  (** Helpers for common statement constructs *)

  (** Wrap the list of statements in a block if it isn't a singleton block
      already *)
  let block stmts = match stmts with [(Seq _ as b)] -> b | _ -> Seq stmts

  let unblock stmts = match stmts with [Seq stmts] -> stmts | _ -> stmts

  let fori loopvar lower upper body =
    let init = VarDeclaration ({name= loopvar; typ= Int}, Some lower) in
    let cond = Binary (Leq, Variable loopvar, upper) in
    let incr = Assignment ([loopvar], Expressions.plus_one (Variable loopvar)) in
    Seq [init; WhileStmt (cond, block (unblock body @ [incr]))]
end

(* Procedure *)
type procedure =
  { calculus: calculus [@default None]
  ; direction: direction
  ; name: proc_ident
  ; inputs: var_decl list [@default []]
  ; outputs: var_decl list [@default []]
  ; spec: specification list [@default []]
  ; body: statement option [@default None] }
[@@deriving make, sexp]

(* Domain function and axiom *)
type domain_function =
  { name: domain_function_ident
  ; inputs: var_decl list
  ; output: typ
  ; body: expression option }
[@@deriving sexp]

type domain_axiom = {name: domain_axiom_ident; body: expression}
[@@deriving sexp]

(* Domain specification *)
type domain_specification =
  | Function of domain_function
  | Axiom of domain_axiom
[@@deriving sexp]

(* Domain *)
type domain = {name: domain_ident; body: domain_specification list}
[@@deriving sexp]

(* Top-level declarations *)
type declaration = ProcedureDecl of procedure | DomainDecl of domain
[@@deriving sexp]

(* Program *)
type program = declaration list [@@deriving sexp]

module Printing = struct
  (** Pretty-printing of the HeyVL type *)

  open Fmt

  let pp_var_ident ppf (v : string) = pf ppf "%s" v

  let rec pp_expression ppf e =
    match e with
    | Variable v -> pf ppf "%s" v
    | Literal l -> pp_literal ppf l
    | Call (f, args) ->
        pf ppf "@[<hov 2>%s(@[%a@])@]" f (list ~sep:comma pp_expression) args
    | Ite (c, e1, e2) ->
        pf ppf "@[<v 2>ite(@[%a@])@]" (list ~sep:comma pp_expression) [c; e1; e2]
    | Unary (op, e1) -> pp_unary_apply ppf op e1
    | Binary (op, l, r) ->
        pf ppf "@[<hov 2>%a %a %a@]" pp_expression l pp_binary_operator op
          pp_expression r
    | Quantifier (q, vars, annots, body) ->
        pf ppf "@[<v 2>%a [%a] [%a]@,%a@]" pp_quantifier q
          (list ~sep:comma pp_var_decl)
          vars
          (list ~sep:comma pp_quantifier_annotation)
          annots pp_expression body
    | Let (x, eX, eIn) ->
        pf ppf "@[<hov 2>let(@[%a@])@]"
          (list ~sep:comma (fun fmt v ->
               match v with
               | `Var x -> pf fmt "%s" x
               | `Expr ex -> pp_expression fmt ex))
          [`Var x; `Expr eX; `Expr eIn]

  and pp_literal ppf l =
    match l with
    | Boolean b -> pf ppf "%b" b
    | String s -> pf ppf "\"%s\"" s
    | UInt i -> pf ppf "%d" i
    | Fraction (n, d) -> pf ppf "%d/%d" n d
    | Float f -> pf ppf "%f" f
    | Infinity -> pf ppf "∞"

  and pp_unary_apply ppf op e =
    match op with
    | Not -> pf ppf "@[<hov 2>!%a@]" pp_expression e
    | CoNot -> pf ppf "@[<hov 2>~%a@]" pp_expression e
    | Embed -> pf ppf "@[<hov 2>?%a@]" pp_expression e
    | Iverson -> pf ppf "@[<hov 2>[%a]@]" pp_expression e
    | Parens -> pf ppf "@[<hov 2>(%a)@]" pp_expression e

  and pp_binary_operator ppf = function
    | Add -> string ppf "+"
    | Sub -> string ppf "-"
    | Mul -> string ppf "*"
    | Div -> string ppf "/"
    | Mod -> string ppf "%"
    | And -> string ppf "&&"
    | Or -> string ppf "||"
    | Eq -> string ppf "=="
    | Lt -> string ppf "<"
    | Leq -> string ppf "<="
    | Ne -> string ppf "!="
    | Geq -> string ppf ">="
    | Gt -> string ppf ">"
    | Inf -> string ppf "⊓"
    | Sup -> string ppf "⊔"
    | Impl -> string ppf "→"
    | CoImpl -> string ppf "←"
    | Compare -> string ppf "cmp"
    | CoCompare -> string ppf "co-cmp"

  and pp_quantifier ppf = function
    | Inf -> string ppf "inf"
    | Sup -> string ppf "sup"
    | Forall -> string ppf "forall"
    | Exists -> string ppf "exists"

  and pp_var_decl ppf v = pf ppf "%s: %a" v.name pp_typ v.typ

  and pp_quantifier_annotation ppf qa =
    match qa with
    | Trigger exprs ->
        pf ppf "trigger[%a]" (list ~sep:comma pp_expression) exprs

  and pp_typ ppf t =
    match t with
    | Bool -> pf ppf "Bool"
    | Int -> pf ppf "Int"
    | UInt -> pf ppf "UInt"
    | Real -> pf ppf "Real"
    | UReal -> pf ppf "UReal"
    | EUReal -> pf ppf "EUReal"
    | String -> pf ppf "String"
    | Tuple ts -> pf ppf "(%a)" (list ~sep:comma pp_typ) ts
    | List ty -> pf ppf "[]%a" pp_typ ty
    | Custom name -> pf ppf "%s" name

  let pp_direction = function Up -> "co" | Down -> ""

  (* -------------------------- *)
  (* Statements                 *)
  (* -------------------------- *)
  let rec pp_statement ppf s =
    match s with
    | VarDeclaration (decl, init) ->
        pf ppf "@[<hov 2>var %a%a@]" pp_var_decl decl
          (option (fun ppf e -> pf ppf " = %a" pp_expression e))
          init
    | Assignment (vars, e) ->
        pf ppf "@[<hov 2>%a = %a@]"
          (list ~sep:comma pp_var_ident)
          vars pp_expression e
    | Havoc (d, vars) ->
        pf ppf "@[<hov 2>%shavoc %a@]" (pp_direction d)
          (list ~sep:comma pp_var_ident)
          vars
    | Assert (d, e) ->
        pf ppf "@[<hov 2>%sassert %a@]" (pp_direction d) pp_expression e
    | Assume (d, e) ->
        pf ppf "@[<hov 2>%sassume %a@]" (pp_direction d) pp_expression e
    | CompareStmt (d, e) ->
        pf ppf "@[<hov 2>%scompare %a@]" (pp_direction d) pp_expression e
    | Negate d -> pf ppf "%snegate" (pp_direction d)
    | Validate d -> pf ppf "%svalidate" (pp_direction d)
    | Tick e -> pf ppf "tick %a" pp_expression e
    | Weigh e -> pf ppf "weigh %a" pp_expression e
    | Demonic (l, r) ->
        pf ppf "@[<v 2>if ⊓ %a else %a@]" pp_statement l pp_statement r
    | Angelic (l, r) ->
        pf ppf "@[<v 2>if ⊔ %a else %a@]" pp_statement l pp_statement r
    | Additive (l, r) ->
        pf ppf "@[<v 2>if ⊕ %a else %a@]" pp_statement l pp_statement r
    | IfStmt (c, s1, s2) ->
        pf ppf "@[<v 2>if %a %a@]@ @[<v 2>else %a@]" pp_expression c
          pp_statement s1 pp_statement s2
    | WhileStmt (c, b) ->
        pf ppf "@[<v 2>while %a %a@]" pp_expression c pp_statement b
    | Seq stmts ->
        pf ppf "{@;<1 2>@[<v>%a@]@;<1>}" (list ~sep:cut pp_statement) stmts
        (* | Seq stmts -> pf ppf "@[<v 2>{@,%a@]@,}" (list ~sep:cut
           pp_statement) stmts *)
    | Annotation (name, inputs, stmt) ->
        pf ppf "@[<v 2>%@%s(@[%a@]) @,%a@]@," name
          (list ~sep:comma pp_expression)
          inputs pp_statement stmt
    | Label lbl -> pf ppf "label %s" lbl
    | SingleLineComment c -> pf ppf "// %s" c

  (* -------------------------- *)
  (* Procedure, Specification   *)
  (* -------------------------- *)
  let pp_specification ppf s =
    match s with
    | Requires e -> pf ppf "pre %a" pp_expression e
    | Ensures e -> pf ppf "post %a" pp_expression e

  let pp_procedure ppf p =
    pf ppf "@[<v 2>%a%sproc %s (@[%a@]) -> (@[%a@])@,%a@,%a@]"
      (option (fun fmt c -> pf fmt "%@%s " c))
      p.calculus (pp_direction p.direction) p.name
      (list ~sep:comma pp_var_decl)
      p.inputs
      (list ~sep:comma pp_var_decl)
      p.outputs
      (list ~sep:cut pp_specification)
      p.spec (option pp_statement) p.body

  (* -------------------------- *)
  (* Domain, Functions, Axioms  *)
  (* -------------------------- *)
  let pp_domain_function ppf (f : domain_function) =
    pf ppf "@[<v 2>func %s(@[%a@]) : %a = %a@]" f.name
      (list ~sep:comma pp_var_decl)
      f.inputs pp_typ f.output (option pp_expression) f.body

  let pp_domain_axiom ppf (a : domain_axiom) =
    pf ppf "@[<v 2>axiom %s %a@]" a.name pp_expression a.body

  let pp_domain_specification ppf = function
    | Function f -> pp_domain_function ppf f
    | Axiom a -> pp_domain_axiom ppf a

  let pp_domain ppf d =
    pf ppf "@[<v 2>domain %s {@,%a@]@,}" d.name
      (list ~sep:cut pp_domain_specification)
      d.body

  let pp_declaration ppf = function
    | ProcedureDecl p -> pp_procedure ppf p
    | DomainDecl d -> pp_domain ppf d

  let pp_program ppf prog =
    pf ppf "@[<v>%a@]" (list ~sep:cut pp_declaration) prog
end
