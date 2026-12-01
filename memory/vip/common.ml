(* Things mostly taken unchanged from the concrete memory model that
   we might want to put in a common module *)
open Ctype

let ident_equal x y =
  Symbol.instance_Basic_classes_Eq_Symbol_identifier_dict.isEqual_method x y

let offsetsof ?ignore_flexible tagDefs tag_sym =
  Ocaml_implementation.offsetsof ?ignore_flexible (Ocaml_implementation.get ()) tagDefs tag_sym
(* TODO(state-removal) *)
let sizeof ~tagDefs ty = Ocaml_implementation.sizeof (Ocaml_implementation.get ()) tagDefs ty
let alignof ~tagDefs ty = Ocaml_implementation.alignof (Ocaml_implementation.get ()) tagDefs ty
