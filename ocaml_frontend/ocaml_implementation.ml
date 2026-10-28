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

type t = {
  name: string;
  details: string;
  sizeof_pointer: int option;
  alignof_pointer: int option;
  max_alignment: int;
  is_signed_ity: integerType -> bool;
  sizeof_ity: integerType -> int option;
  precision_ity: integerType -> int option;
  sizeof_fty: floatingType -> int option;
  alignof_ity: integerType -> int option;
  alignof_fty: floatingType -> int option;
  (* the integer type compatible with an enumerated type whose enumeration constants have
   * the given values (STD §6.7.2.2#4) *)
  integer_type_for_enum: Z.t list -> integerType;
  (* the integer types compatible with the enumerated types of the program (they are known
   * to the desugaring, which builds the implementation with them) *)
  enum_types: (Symbol.sym, integerType) Pmap.map;
  (* builds the same implementation with the given enumerated types *)
  with_enum_types: (Symbol.sym, integerType) Pmap.map -> t;
  typeof_enum: Symbol.sym -> integerType;
  type_alias_map: type_alias_map;
}

module type Implementation = sig
  val impl: t
end

(* TODO: move this to Symbol.ml once it has been transfered from Lem *)
let empty_sym_map = Pmap.empty Symbol.compare_sym

module Common = struct
  let normalise_integerType_ type_alias_map typeof_enum ity =
    let aux_ibty = function
      | IntN_t n ->
          Option.get (type_alias_map.intN_t_alias n)
      | Int_leastN_t n ->
          Option.get (type_alias_map.int_leastN_t_alias n)
      | Int_fastN_t n ->
          Option.get (type_alias_map.int_fastN_t_alias n)
      | Intmax_t ->
          type_alias_map.intmax_t_alias
      | Intptr_t ->
          type_alias_map.intptr_t_alias
      | ibty -> ibty in
  match ity with
    | Signed ibty ->
        Signed (aux_ibty ibty)
    | Unsigned ibty ->
        Unsigned (aux_ibty ibty)
    | Enum tag_sym ->
        typeof_enum tag_sym
    | Wchar_t ->
        type_alias_map.wchar_t_alias
    | Wint_t ->
        type_alias_map.wint_t_alias
    | Size_t ->
        type_alias_map.size_t_alias
    | Ptrdiff_t ->
        type_alias_map.ptrdiff_t_alias
    | ity ->
        ity

  let precision_ity ~sizeof_ity ~is_signed_ity ity =
    match sizeof_ity ity with
      | Some n ->
          if is_signed_ity ity then
            Some (8*n-1)
          else
            Some (8*n)
      | None ->
          None
  
  (* NOTE: some of them are not implementation defined *)
  let is_signed_ity ~typeof_enum ~char_is_signed ity =
    let ity' =
      match ity with
        | Enum tag_sym ->
            typeof_enum tag_sym
        | _ ->
            ity in
    match ity' with
      | Char ->
          char_is_signed
      | Bool ->
          false
      | Signed _ ->
          true
      | Unsigned _ ->
          false
      | Enum tag_sym ->
          assert false
      | Size_t ->
          (* STD §7.19#2 *)
          false
      | Wchar_t ->
          true
      | Wint_t ->
          true
      | Ptrdiff_t ->
          (* STD §7.19#2 *)
          true
      | Ptraddr_t ->
          false

  let typeof_enum enum_types tag_sym =
    match Pmap.lookup tag_sym enum_types with
    | None ->
        failwith @@
          "Ocaml_implementation.typeof_enum: '" ^
          Symbol.instance_Show_Show_Symbol_sym_dict.show_method tag_sym ^
          "' was not registered"
    | Some z ->
        z
end

let normalise_integerType impl =
  Common.normalise_integerType_ impl.type_alias_map impl.typeof_enum

module DefaultImpl = struct
  let name = "clang9_x86_64-apple-darwin16.7.0"
  let details = "Apple LLVM version 9.0.0 (clang-900.0.38)\nTarget: x86_64-apple-darwin16.7.0"

  let sizeof_pointer =
    Some 8

  let alignof_pointer =
    Some 8

  (* NOTE: for enums implementation we follow GCC, since Clang doesn't document
     it's implementation details... *)
  let integer_type_for_enum ns =
    (* NOTE: we don't support GCC's -fshort-enums option *)
    if List.exists (fun n -> Z.lt n Z.zero) ns then
      Signed Int_
    else
      Unsigned Int_

  (* NOTE: this is the alignment of __int128 (GNU extension) *)
  let max_alignment =
    16
  
  let type_alias_map =
    let n_t_aliases = function
    | 8  -> Some Ichar
    | 16 -> Some Short
    | 32 -> Some Int_
    | 64 -> Some Long
    | _  -> None in
    {
    intN_t_alias= n_t_aliases;
    int_leastN_t_alias= n_t_aliases;
    int_fastN_t_alias= n_t_aliases;
    intmax_t_alias= Long;
    intptr_t_alias= Long;
    wchar_t_alias= Signed Int_; (*TODO: check *)
    wint_t_alias= Signed Int_;
    size_t_alias= Unsigned Long;
    ptrdiff_t_alias= Signed Long;
  }

  let sizeof_ity typeof_enum ity =
    match Common.normalise_integerType_ type_alias_map typeof_enum ity with
      | Char
      | Bool ->
          Some 1
      | Signed ibty
      | Unsigned ibty ->
          Some begin match ibty with
            | Ichar ->
                1
            | Short ->
                2
            | Int_ ->
                4
            | Long
            | LongLong ->
                8
            | Int128 ->
                16
            | IntN_t _
            | Int_leastN_t _
            | Int_fastN_t _
            | Intmax_t
            | Intptr_t ->
                assert false
          end
      | Enum _
      | Wchar_t
      | Wint_t
      | Size_t
      | Ptrdiff_t ->
          assert false
      | Ptraddr_t ->
          Some 8

  let sizeof_fty = function
    | RealFloating Float ->
        Some 8 (* TODO:hack ==> 4 *)
    | RealFloating Double ->
        Some 8
    | RealFloating LongDouble ->
        Some 8 (* TODO:hack ==> 16 *)

  let alignof_ity typeof_enum ity =
    match Common.normalise_integerType_ type_alias_map typeof_enum ity with
      | Char
      | Bool ->
          Some 1
      | Signed ibty
      | Unsigned ibty ->
          Some begin match ibty with
            | Ichar ->
                1
            | Short ->
                2
            | Int_ ->
                4
            | Long
            | LongLong ->
                8
            | Int128 ->
                16
            | IntN_t _
            | Int_leastN_t _
            | Int_fastN_t _
            | Intmax_t
            | Intptr_t ->
                assert false
          end
      | Enum _
      | Wchar_t
      | Wint_t
      | Size_t
      | Ptrdiff_t ->
          assert false
      | Ptraddr_t ->
          Some 8

  let alignof_fty = function
    | RealFloating Float ->
        Some 8 (* TODO:hack ==> 4 *)
    | RealFloating Double ->
        Some 8
    | RealFloating LongDouble ->
        Some 8 (* TODO:hack ==> 16 *)
  
  (* CAUTION!! new implementions based on DefaultImpl should redefine this *)
  let rec mk enum_types : t =
    let typeof_enum = Common.typeof_enum enum_types in
    let is_signed_ity = Common.is_signed_ity ~typeof_enum ~char_is_signed:true in
    let sizeof_ity = sizeof_ity typeof_enum in
    {
      name;
      details;
      sizeof_pointer;
      alignof_pointer;
      max_alignment;
      is_signed_ity;
      sizeof_ity;
      precision_ity= Common.precision_ity ~sizeof_ity ~is_signed_ity;
      sizeof_fty;
      alignof_ity= alignof_ity typeof_enum;
      alignof_fty;
      integer_type_for_enum;
      enum_types;
      with_enum_types= mk;
      typeof_enum;
      type_alias_map;
    }

  let impl: t =
    mk empty_sym_map
end


(* module DefactoImpl = struct
  include DefaultImpl

  (* TODO:
    The observable, integer range of a uintptr_t is the same as that
    of a ptraddr_t (or ptrdiff_t for intptr_t ), despite the increased
    alignment and storage requirements.
   *)

  let sizeof_ity = function
    | Signed Intptr_t  | Unsigned Intptr_t -> Some 16
    | ity ->  DefaultImpl.sizeof_ity ity

  let alignof_ity = function
    | Signed Intptr_t  | Unsigned Intptr_t -> Some 16
    | ity ->  DefaultImpl.alignof_ity ity
  
  let impl = { DefaultImpl.impl with
    sizeof_ity;
    alignof_ity;
  }
end *)

module MorelloImpl = struct
  let name = "clang11_aarch64-unknown-freebsd13"
  let details = "clang version 11.0.0\nTarget: Morello"

  let sizeof_pointer =
    Some 16

  let alignof_pointer =
    Some 16

  let max_alignment =
    16
  
  let type_alias_map = { DefaultImpl.type_alias_map with
    intptr_t_alias= LongLong;
  }

  let integer_type_for_enum = DefaultImpl.integer_type_for_enum

  (* NOTE: (u)intptr_t hold capabilities; they are tested before the normalisation,
     because their alias (long long) has the size of the default implementation *)
  let alignof_ity typeof_enum = function
    | Signed Intptr_t
    | Unsigned Intptr_t -> Some 16
    | ity ->  DefaultImpl.alignof_ity typeof_enum ity

  let sizeof_ity typeof_enum = function
    | Signed Intptr_t
    | Unsigned Intptr_t -> Some 16
    | ity ->  DefaultImpl.sizeof_ity typeof_enum ity
  
  let sizeof_fty = DefaultImpl.sizeof_fty
  let alignof_fty = DefaultImpl.alignof_fty

  let rec mk enum_types : t =
    let typeof_enum = Common.typeof_enum enum_types in
    let is_signed_ity = Common.is_signed_ity ~typeof_enum ~char_is_signed:true in
    let sizeof_ity = sizeof_ity typeof_enum in
    {
      name;
      details;
      sizeof_pointer;
      alignof_pointer;
      max_alignment;
      is_signed_ity;
      sizeof_ity;
      precision_ity= Common.precision_ity ~sizeof_ity ~is_signed_ity;
      sizeof_fty;
      alignof_ity= alignof_ity typeof_enum;
      alignof_fty;
      integer_type_for_enum;
      enum_types;
      with_enum_types= mk;
      typeof_enum;
      type_alias_map;
    }

  let impl: t =
    mk empty_sym_map
end


(* LP64 *)
module HafniumImpl = struct
  let name = "hafnium_aarch64-none-eabi"
  let details = "TODO"

  (* let sizeof_fty = function
    | RealFloating Float ->
        Some 4
    | RealFloating Double ->
        Some 8
    | RealFloating LongDouble ->
        Some 16 *)

  (* let alignof_fty = function
    | RealFloating Float ->
        Some 4
    | RealFloating Double ->
        Some 8
    | RealFloating LongDouble ->
        Some 16 *)
  
  let rec mk enum_types : t =
    let typeof_enum = Common.typeof_enum enum_types in
    let is_signed_ity = Common.is_signed_ity ~typeof_enum ~char_is_signed:false in
    let sizeof_ity= DefaultImpl.sizeof_ity typeof_enum in
    {
      name;
      details;
      sizeof_pointer= DefaultImpl.sizeof_pointer;
      alignof_pointer= DefaultImpl.alignof_pointer;
      max_alignment= DefaultImpl.max_alignment;
      is_signed_ity;
      sizeof_ity;
      precision_ity= Common.precision_ity ~sizeof_ity ~is_signed_ity;
      sizeof_fty= DefaultImpl.sizeof_fty;
      alignof_ity= DefaultImpl.alignof_ity typeof_enum;
      alignof_fty= DefaultImpl.alignof_fty;
      integer_type_for_enum= DefaultImpl.integer_type_for_enum;
      enum_types;
      with_enum_types= mk;
      typeof_enum;
      type_alias_map= DefaultImpl.type_alias_map;
    }

  let impl: t =
    mk empty_sym_map
end


let hafniumIntImpl: IntegerImpl.implementation =
  let open IntegerImpl in
  make_implementation Two'sComplement 
  HafniumImpl.impl.is_signed_ity
  (fun ity ->
    match HafniumImpl.impl.precision_ity ity with
      | Some n -> n
      | None   -> assert false)
  (normalise_integerType HafniumImpl.impl)
  (Size_t)
  (Ptrdiff_t)
  (Ptraddr_t)


let with_enum_types impl enum_types =
  impl.with_enum_types enum_types

(* [add_enum_types impl enum_types] is [impl] with the enumerated types of [enum_types]
   in addition to its own *)
let add_enum_types impl enum_types =
  impl.with_enum_types
    (Pmap.fold (fun tag_sym ity acc -> Pmap.add tag_sym ity acc) enum_types impl.enum_types)

let integer_type_for_enum impl ns =
  impl.integer_type_for_enum ns


(* TODO: this is horrible... *)
let (set, insert_enum_types, get)
  : (t -> unit) * ((Symbol.sym, integerType) Pmap.map -> unit) * (unit -> t) =
  (* NOTE: to prevent nasty bugs the setter can only be called once *)
  let selected =
    ref (false, DefaultImpl.impl) in
  ( begin fun new_impl ->
      if fst !selected then
        failwith "Ocaml_implementation: attempted a second set() of the implementation"
      else
        selected := (true, new_impl)
    end
  , (* NOTE: called by the pipeline once the desugaring of a translation unit is done; the
       stages after the desugaring are given the implementation as a parameter, but the
       memory models still read this reference *)
    begin fun enum_types ->
      selected := (fst !selected, add_enum_types (snd !selected) enum_types)
    end
  , begin fun () ->
      snd !selected
    end )


module Z = struct
  include Z
  let modulus = erem
end

exception Missing_implementation_detail of string

let sizeof_pointer impl = impl.sizeof_pointer
let alignof_pointer impl = impl.alignof_pointer
let max_alignment impl = impl.max_alignment
let is_signed_ity impl = impl.is_signed_ity
let sizeof_ity impl = impl.sizeof_ity
let precision_ity impl = impl.precision_ity
let sizeof_fty impl = impl.sizeof_fty
let alignof_ity impl = impl.alignof_ity
let alignof_fty impl = impl.alignof_fty

(* TODO: memoise this, it's stupid to recompute this every time... *)
(* NOTE: returns ([(member, type, offset)], last_offset) *)
let rec offsetsof ?(ignore_flexible=false) impl tagDefs tag_sym =
  let open Z in
  match Pmap.find tag_sym tagDefs with
  | _, _, StructDef (membrs_, flexible_opt) ->
      let membrs_ =
        List.map (function
          | Ctype.Member_designated (memb, membr) ->
              (memb, membr)
          | Ctype.Member_bitfield _ ->
              Cerb_diagnostic.internal_error
                "TODO(bit-fields): Ocaml_implementation.offsetsof"
        ) (Ctype.member_classes membrs_) in
      (* NOTE: the offset of a flexible array member is just like
          that of any other member *)
      let membrs = match flexible_opt with
      | None -> membrs_
      | Some (FlexibleArrayMember (attrs, ident, qs, ty)) ->
          if ignore_flexible then
            membrs_
          else
            membrs_ @ [(Ctype.Member_named ident, (attrs, None, qs, ty))] in
      let (xs, maxoffset) =
        List.fold_left (fun (xs, last_offset) (membr, (_, align_opt, _, ty)) ->
          let size = sizeof impl tagDefs ty in
          let align =
            match align_opt with
            | None -> alignof impl tagDefs ty
            | Some (AlignInteger al_n) -> al_n
            | Some (AlignType al_ty) -> alignof impl tagDefs al_ty in
          let x = modulus last_offset align in
          let pad = if equal x zero then zero else sub align x in
          ((membr, ty, add last_offset pad) :: xs, add (add last_offset pad) size)
        ) ([], zero) membrs in
      (List.rev xs, maxoffset)
  | _, _, UnionDef membrs ->
      (List.map (function
         | Ctype.Member_designated (memb, (_, _, _, ty)) ->
             (memb, ty, zero)
         | Ctype.Member_bitfield _ ->
             Cerb_diagnostic.internal_error
              "TODO(bit-fields): Ocaml_implementation.offsetsof"
       ) (Ctype.member_classes membrs), zero)


and sizeof impl tagDefs (Ctype (_, ty) as cty) : Z.t =
  let open Z in
  match ty with
  | Void | Array (_, None) | Function _ | FunctionNoParams _ ->
      assert false
  | Basic (Integer ity) ->
      begin match impl.sizeof_ity ity with
      | Some n -> of_int n
      | None -> raise @@ Missing_implementation_detail "sizeof an ITY"
      end
  | Basic (Floating fty) ->
      begin match impl.sizeof_fty fty with
      | Some n -> of_int n
      | None -> raise @@ Missing_implementation_detail "sizeof a FLOAT"
      end
  | Array (elem_ty, Some n) ->
      mul n (sizeof impl tagDefs elem_ty)
  | Pointer _ ->
      begin match impl.sizeof_pointer with
      | Some n -> of_int n
      | None -> raise @@ Missing_implementation_detail "sizeof a POINTER"
      end
  | Atomic atom_ty ->
      sizeof impl tagDefs atom_ty
  | Struct tag_sym ->
      (* NOTE: the potential flexible array member indirectly take part in the size
          by potentially introducing trailling padding bytes if its presence increases
          the alignment requirement. This is done by the call the to alignof here.
          But other than for these padding bytes, it is not counted in the size
          (hence the `ignore_flexible` in the call to offsetof) *)
      let (_, max_offset) = offsetsof ~ignore_flexible:true impl tagDefs tag_sym in
      let align = alignof impl tagDefs cty in
      let x = modulus max_offset align in
      if equal x zero then max_offset else Z.add max_offset (Z.sub align x)
  | Union tag_sym ->
      begin match Pmap.find tag_sym tagDefs with
      | _, _, StructDef _ -> assert false
      | _, _, UnionDef membrs ->
          let membrs =
            List.map (function
              | Ctype.Member_designated (memb, membr) ->
                  (memb, membr)
              | Ctype.Member_bitfield _ ->
                  Cerb_diagnostic.internal_error
                    "TODO(bit-fields): Ocaml_implementation.sizeof"
            ) (Ctype.member_classes membrs) in
          let (max_size, max_align) =
            List.fold_left (fun (acc_size, acc_align) (_, (_, align_opt, _, ty)) ->
              let align =
                match align_opt with
                | None -> alignof impl tagDefs ty
                | Some (AlignInteger al_n) -> al_n
                | Some (AlignType al_ty) -> alignof impl tagDefs al_ty in
              (max acc_size (sizeof impl tagDefs ty), max acc_align align)
            ) (zero, zero) membrs in
          (* NOTE: adding padding at the end to satisfy the alignment constraints *)
          let x = modulus max_size max_align in
          if equal x zero then max_size else add max_size (sub max_align x)
      end
  | Byte ->
      of_int 1

and alignof impl tagDefs (Ctype (_, ty)) : Z.t =
  match ty with
  | Void -> assert false
  | Basic (Integer ity) ->
      begin match impl.alignof_ity ity with
      | Some n -> Z.of_int n
      | None -> raise @@ Missing_implementation_detail "alignof an INTEGER"
      end
  | Basic (Floating fty) ->
      begin match impl.alignof_fty fty with
      | Some n -> Z.of_int n
      | None -> raise @@ Missing_implementation_detail "alignof a FLOATING"
      end
  | Array (elem_ty, _) -> alignof impl tagDefs elem_ty
  | Function _
  | FunctionNoParams _ -> assert false
  | Pointer _ ->
      begin match impl.alignof_pointer with
      | Some n -> Z.of_int n
      | None -> raise @@ Missing_implementation_detail "alignof a POINTER"
      end
  | Atomic atom_ty ->
      alignof impl tagDefs atom_ty
  | Struct tag_sym ->
      begin match Pmap.find tag_sym tagDefs with
      | _, _, UnionDef _ -> assert false
      | _, _, StructDef (membrs, flexible_opt)  ->
          let membrs =
            List.map (function
              | Ctype.Member_designated (memb, membr) ->
                  (memb, membr)
              | Ctype.Member_bitfield _ ->
                  Cerb_diagnostic.internal_error
                    "TODO(bit-fields): Ocaml_implementation.alignof"
            ) (Ctype.member_classes membrs) in
          (* NOTE: we take into account the potential flexible array member by tweaking
              the accumulator init of the fold. *)
          let init = match flexible_opt with
            | None -> Z.zero
            | Some (FlexibleArrayMember (_, _, _, elem_ty)) ->
                alignof impl tagDefs (Ctype ([], Array (elem_ty, None))) in
          (* NOTE: Structs (and unions) alignment is that of the maximum alignment
              of any of their components. *)
          List.fold_left (fun acc (_, (_, align_opt, _, ty)) ->
            let memb_align =
              match align_opt with
              | None -> alignof impl tagDefs ty
              | Some (AlignInteger al_n) -> al_n
              | Some (AlignType al_ty) -> alignof impl tagDefs al_ty in
            max memb_align acc
          ) init membrs
      end
  | Union tag_sym ->
      begin match Pmap.find tag_sym tagDefs with
      | _, _, StructDef _ -> assert false
      | _, _, UnionDef membrs ->
          let membrs =
            List.map (function
              | Ctype.Member_designated (memb, membr) ->
                  (memb, membr)
              | Ctype.Member_bitfield _ ->
                  Cerb_diagnostic.internal_error
                    "TODO(bit-fields): Ocaml_implementation.alignof"
            ) (Ctype.member_classes membrs) in
          (* NOTE: Structs (and unions) alignment is that of the maximum alignment
              of any of their components. *)
          List.fold_left (fun acc (_, (_, align_opt, _, ty)) ->
            let memb_align =
              match align_opt with
              | None ->
                  alignof impl tagDefs ty
              | Some (AlignInteger al_n) ->
                  al_n
              | Some (AlignType al_ty) ->
                alignof impl tagDefs al_ty in
            max memb_align acc
          ) Z.zero membrs
      end
  | Byte ->
      Z.one


let min_of_ity impl ity =
  let open Z in
  (* aliased types (size_t, wchar_t, ...) and enumerated types have the range of the
    * standard integer type the implementation chooses for them *)
  let ity = normalise_integerType impl ity in
  match ity with
  | Char ->
      if is_signed_ity impl Char then
        neg (pow (of_int 2) Stdlib.(8-1))
      else
        zero
  | Bool
  | Size_t
  | Wchar_t (* TODO: it is implementation defined if unsigned *)
  | Unsigned _ ->
      (* all of these are unsigned *)
      zero
  | Ptrdiff_t
  | Wint_t
  | Signed _ ->
      (* and all of these are signed *)
      begin match sizeof_ity impl ity with
      | Some n ->
          neg (pow (of_int 2) Stdlib.(8*n-1))
      | None ->
          raise @@ Missing_implementation_detail "sizeof an ITY"
      end
  | Ptraddr_t -> zero
  | Enum _ ->
      assert false (* handled above *)

let max_of_ity impl ity =
  let open Z in
  (* aliased types (size_t, wchar_t, ...) and enumerated types have the range of the
    * standard integer type the implementation chooses for them *)
  let ity = normalise_integerType impl ity in
  match sizeof_ity impl ity with
  | Some n ->
      let signed_max =
        sub (pow (of_int 2) Stdlib.(8*n-1)) (of_int 1) in
      let unsigned_max =
        sub (pow (of_int 2) Stdlib.(8*n)) (of_int 1) in
      begin match ity with
      | Char ->
          if is_signed_ity impl Char then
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
      | Ptraddr_t ->
          unsigned_max
      | Enum _ ->
          assert false (* handled above *)
      end
  | None ->
      raise @@ Missing_implementation_detail "sizeof an ITY"

let offsetof impl tagDefs tag_sym memb =
  match offsetsof impl tagDefs tag_sym with
  | (xs, _) ->
      let pred (memb', _, _) =
        Ctype.member_designatorEqual memb' memb in
      begin match List.find_opt pred xs with
      | Some (_, _, offset) -> Some offset
      | None -> None
      end
  | exception Not_found ->
      None
