open Ctype

type type_alias_map = {
  intN_t_alias: int -> integerBaseType option;
  int_leastN_t_alias: int -> integerBaseType option;
  int_fastN_t_alias: int -> integerBaseType option;
  intmax_t_alias: integerBaseType;
  intptr_t_alias: integerBaseType;
  wchar_t_alias: integerType;
  wint_t_alias: integerType;
  size_t_alias: integerType;
  ptrdiff_t_alias: integerType;
}

type t
val set: t -> unit
val get: unit -> t

val normalise_integerType: t -> integerType -> integerType

module type Implementation = sig
  val impl: t
end

module DefaultImpl: Implementation
(* module DefactoImpl: Implementation *)
module MorelloImpl: Implementation
module HafniumImpl: Implementation

val hafniumIntImpl: IntegerImpl.implementation

val sizeof_pointer: t -> int option
val alignof_pointer: t -> int option 
val max_alignment: t -> int
val is_signed_ity: t -> integerType -> bool
val sizeof_ity: t -> Ctype.integerType -> int option
val precision_ity: t -> Ctype.integerType -> int option
val sizeof_fty: t -> Ctype.floatingType -> int option
val alignof_ity: t -> Ctype.integerType -> int option
val alignof_fty: t -> Ctype.floatingType -> int option
val register_enum: t -> Symbol.sym -> Z.t list -> bool
val typeof_enum: t -> Symbol.sym -> integerType


val offsetsof :
  ?ignore_flexible:bool ->
  t ->
  (Symbol.sym, (Cerb_location.t * Ctype.tag_definition)) Pmap.map ->
  Symbol.sym ->
  (Symbol.identifier * Ctype.ctype * Z.t) list * Z.t

val sizeof :
  t ->
  (Symbol.sym, (Cerb_location.t * Ctype.tag_definition)) Pmap.map ->
  Ctype.ctype ->
  Z.t

val alignof :
  t ->
  (Symbol.sym, (Cerb_location.t * Ctype.tag_definition)) Pmap.map ->
  Ctype.ctype ->
  Z.t
