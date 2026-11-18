open Cerb_pp_prelude

open Mem_common

let pp_unaryOperator (o:AilSyntax.unaryOperator) =
  match o with
  | Plus -> !^ "Plus"
  | Minus -> !^ "Minus"
  | Bnot -> !^ "Bnot"
  | Address -> !^ "Address"
  | Indirection -> !^ "Indirection"
  | PostfixIncr -> !^ "PostfixIncr"
  | PostfixDecr -> !^ "PostfixDecr"

let pp_derivecap_op = function
  | DCunary u -> pp_unaryOperator u
  | DCbinary b -> !^ "TODO:binary"

let pp_pure_memop = function
  | DeriveCap (bop, is_signed) ->
      !^ "DeriveCap" ^^ P.brackets (pp_derivecap_op bop)
  | CapAssignValue ->
      !^ "CapAssignValue"
  | Ptr_tIntValue ->
      !^ "Ptr_tIntValue"
  | ByteFromInt ->
      !^"ByteFromInt"
  | IntFromByte ->
      !^"IntFromByte"

let pp_memop = function
  | PtrEq ->
      !^ "PtrEq"
  | PtrNe ->
      !^ "PtrNe"
  | PtrLt ->
      !^ "PtrLt"
  | PtrGt ->
      !^ "PtrGt"
  | PtrLe ->
      !^ "PtrLe"
  | PtrGe ->
      !^ "PtrGe"
  | Ptrdiff ->
      !^ "Ptrdiff"
  | IntFromPtr ->
      !^ "IntFromPtr"
  | PtrFromInt ->
      !^ "PtrFromInt"
  | PtrValidForDeref ->
      !^ "PtrValidForDeref"
  | PtrWellAligned ->
      !^ "PtrWellAligned"
  | Memcmp ->
      !^ "Memcmp"
  | Memcpy ->
      !^ "Memcpy"
  | Realloc ->
      !^ "Realloc"
  | Va_start ->
      !^ "Va_start"
  | Va_copy ->
      !^ "Va_copy"
  | Va_arg ->
      !^ "Va_arg"
  | Va_end ->
      !^ "Va_end"
  | PtrArrayShift ->
      !^ "PtrArrayShift"
  | PtrMemberShift (tag_sym, membr_ident) ->
      !^ "PtrMemberShift" ^^ P.brackets (!^ (Pp_symbol.to_string_pretty tag_sym) ^^ P.comma ^^^ Pp_symbol.pp_identifier membr_ident)
  | Copy_alloc_id ->
      !^ "Copy_alloc_id"
  | CHERI_intrinsic (str, (ret_ty, tys)) ->
      let fun_ty = Ctype.(Ctype ([], Function ((no_qualifiers, ret_ty), List.map (fun ty -> (no_qualifiers, ty, false)) tys, false))) in
      !^ ("cheri_" ^ str) ^^ P.brackets (P.squotes (Pp_core_ctype.pp_ctype fun_ty))


(* let pp_pointer_shift = Impl.pp_pointer_shift *)
(*
let pp_pointer_value = failwith "Impl.pp_pointer_value"
let pp_integer_value = failwith "Impl.pp_integer_value"
let pp_integer_value_for_core = failwith "Impl.pp_integer_value_for_core"
let pp_mem_value = failwith "Impl.pp_mem_value"
let pp_pretty_pointer_value = failwith "Impl.pp_pretty_pointer_value"
let pp_pretty_integer_value = failwith "Impl.pp_pretty_integer_value"
let pp_pretty_mem_value = failwith "Impl.pp_pretty_mem_value"
*)
