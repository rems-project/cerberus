(* Things mostly taken unchanged from the concrete memory model that
   we might want to put in a common module *)
open Ctype

let member_equal = Ctype.member_designatorEqual

let offsetsof ?ignore_flexible tagDefs tag_sym =
  Ocaml_implementation.offsetsof ?ignore_flexible (Ocaml_implementation.get ()) tagDefs tag_sym
(* TODO(state-removal) *)
let sizeof ~tagDefs ty = Ocaml_implementation.sizeof (Ocaml_implementation.get ()) tagDefs ty
let alignof ~tagDefs ty = Ocaml_implementation.alignof (Ocaml_implementation.get ()) tagDefs ty
