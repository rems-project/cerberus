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

let ity_max ity =
  let open Z in
  match (Ocaml_implementation.get ()).sizeof_ity ity with
    | Some n ->
        let signed_max =
          sub (pow (of_int 2) Stdlib.(8*n-1)) one in
        let unsigned_max =
          sub (pow (of_int 2) Stdlib.(8*n)) one in
        (* aliased types (size_t, wchar_t, ...) and enumerated types have the
         * range of the standard integer type the implementation chooses for them *)
        let ity =
          Ocaml_implementation.normalise_integerType (Ocaml_implementation.get ()) ity in
        begin match ity with
          | Char ->
              if (Ocaml_implementation.get ()).is_signed_ity Char then
                signed_max
              else
                unsigned_max
          | Bool ->
              (* TODO: not sure about this (maybe it should be 1 and not 255? *)
              unsigned_max
          | Size_t
          | Wchar_t (* TODO: it is implementation defined if unsigned *)
          | Unsigned _ ->
              unsigned_max
          | Ptrdiff_t
          | Wint_t (* TODO *)
          | Signed _ ->
              signed_max
          |  Ptraddr_t ->
              unsigned_max
          | Enum nm ->
              assert false
        end
    | None ->
        failwith "the VIP memory model requires a complete implementation MAX"

let ity_min ity =
  let open Z in
  (* aliased types (size_t, wchar_t, ...) and enumerated types have the range of the
   * standard integer type the implementation chooses for them *)
  let ity =
    Ocaml_implementation.normalise_integerType (Ocaml_implementation.get ()) ity in
  match ity with
    | Char ->
        if (Ocaml_implementation.get ()).is_signed_ity Char then
          neg (pow (of_int 2) Stdlib.(8-1))
        else
          zero
    | Bool
    | Size_t
    | Wchar_t (* TODO: it is implementation defined if unsigned *)
    | Wint_t
    | Unsigned _ ->
        (* all of these are unsigned *)
        zero
    | Ptrdiff_t
    | Signed _ ->
        (* and all of these are signed *)
        begin match (Ocaml_implementation.get ()).sizeof_ity ity with
          | Some n ->
              neg (pow (of_int 2) Stdlib.(8*n-1))
          | None ->
              failwith "the VIP memory model requires a complete implementation MIN"
        end
    | Ptraddr_t -> zero
    | Enum _ ->
        assert false
