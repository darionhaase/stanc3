(** Stan-program-specific HeyVL generation *)

open Middle

val stanc_args_to_print : string ref
val lower_program : Settings.heyvl_settings -> Program.Typed.t -> HeyVL.program
