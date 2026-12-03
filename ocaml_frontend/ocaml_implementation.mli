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
val insert_enum_types: (Symbol.sym, integerType) Pmap.map -> unit

val with_enum_types: t -> (Symbol.sym, integerType) Pmap.map -> t
val integer_type_for_enum: t -> Z.t list -> integerType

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

val min_of_ity: t -> Ctype.integerType -> Z.t
val max_of_ity: t -> Ctype.integerType -> Z.t


val offsetsof :
  ?ignore_flexible:bool ->
  t ->
  Ctype.tag_definitions ->
  Symbol.sym ->
  (Ctype.member_designator * Ctype.ctype * Z.t) list * Z.t

(* The offset of a member of a structure or union type ([None] if there is no tag
 * definition for the tag, or if it has no such member) *)
val offsetof :
  t ->
  Ctype.tag_definitions ->
  Symbol.sym ->
  Ctype.member_designator ->
  Z.t option

val sizeof :
  t ->
  Ctype.tag_definitions ->
  Ctype.ctype ->
  Z.t

val alignof :
  t ->
  Ctype.tag_definitions ->
  Ctype.ctype ->
  Z.t
