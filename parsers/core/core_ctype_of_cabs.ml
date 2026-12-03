(* The Ctype.ctype denoted by a C type name (as parsed by parsers/c/ctype.mly) in a
 * Core program.
 *
 * NOTE: this is NOT the desugaring of C type names (Cabs_to_ail.desugar_type_name):
 * a type name in a Core program is only a notation for a Ctype.ctype. In particular
 *   - no check of the constraints of C is done here;
 *   - the types of parameters are not adjusted, and the return type of a function
 *     type is taken as it is written;
 *   - a struct or union tag is not resolved here: only its name is recorded (see
 *     symbolify_ctype in the Core parser);
 *   - a typedef name can only be the name of a builtin type (size_t, int32_t, ...).
 * Anything that does not denote a Ctype.ctype is rejected. *)
open Cerb_frontend
open Cabs
open Ctype
open Monomorphic.None

type error = Cerb_location.t * string

(* NOTE: remove once we require OCaml 5.1+ *)
let is_empty = function
  | [] -> true
  | _ -> false

let invalid loc msg : ('a, error) result =
  Error (loc, msg)

let ( let* ) = Result.bind

let rec mapM (f: 'a -> ('b, error) result) : 'a list -> ('b list, error) result =
  function
  | [] ->
      Ok []
  | x :: xs ->
      let* y = f x in
      let* ys = mapM f xs in
      Ok (y :: ys)


(* What has been seen so far of a multiset of type specifiers (STD §6.7.2#2) *)
type sign =
  | Sign_signed
  | Sign_unsigned

type length =
  | Length_short
  | Length_long
  | Length_long_long

type base =
  | Base_void
  | Base_bool
  | Base_char
  | Base_int
  | Base_int128 (* GNU extension: __int128 *)
  | Base_float
  | Base_double
  (* a struct or union type, or a typedef name: no other specifier can come with these *)
  | Base_other of ctype

type seen_specifiers = {
  sign: sign option;     (* `signed` or `unsigned` *)
  length: length option; (* `short`, `long` or `long long` *)
  base: base option;     (* the specifier that is none of the above *)
}


let no_specifiers =
  { sign= None; length= None; base= None }

let is_long = function
  | Some Length_long -> true
  | _ -> false

let is_no_qualifiers = function
  | { const= false; restrict= false; volatile= false } -> true
  | _ -> false


(* The type denoted by a typedef name: only the builtin types have one in Core *)
let ctype_of_typedef_name loc name : (ctype, error) result =
  (* the types that have no C syntax, and are not in Builtins *)
  if String.equal name "byte" then
    Ok (Ctype ([], Byte))
  else if String.equal name "wint_t" then
    Ok (Ctype ([], Basic (Integer Wint_t)))
  else match Builtins.translate_builtin_typenames ("__cerbty_" ^ name) with
    | Some ty ->
        Ok ty
    | None ->
        invalid loc ("unknown type name '" ^ name ^ "'")

(* Adds a specifier to the ones seen so far. This fails if the result is not (part of)
 * one of the multisets of STD §6.7.2#2 (the order of the specifiers does not matter) *)
let add_specifier loc (seen: seen_specifiers) (TSpec (_, spec))
  : (seen_specifiers, error) result
=
  let bad () =
    invalid loc "invalid combination of type specifiers" in
  let add_sign sign =
    match seen with
    | { sign= None; base= (None | Some (Base_char | Base_int | Base_int128)); _ } ->
        Ok { seen with sign= Some sign }
    | _ ->
        bad () in
  let add_base base =
    let is_valid =
      match (base, seen) with
      | (_, { base= Some _; _ }) ->
          false
      | (Base_int, _) ->
          true
      | ((Base_char | Base_int128), { length; _ }) ->
          Option.is_none length
      | (Base_double, { sign; length; _ }) ->
          (* `double` and `long double` *)
          Option.is_none sign && (Option.is_none length || is_long length)
      | ((Base_void | Base_bool | Base_float | Base_other _), { sign; length; _ }) ->
          Option.is_none sign && Option.is_none length in
    if is_valid then Ok { seen with base= Some base } else bad () in
  match spec with
  | TSpec_signed ->
      add_sign Sign_signed
  | TSpec_unsigned ->
      add_sign Sign_unsigned
  | TSpec_short ->
      begin match seen with
        | { length= None; base= (None | Some Base_int); _ } ->
            Ok { seen with length= Some Length_short }
        | _ ->
            bad ()
      end
  | TSpec_long ->
      begin match seen with
        | { length= None; base= (None | Some Base_int); _ }
        | { length= None; base= Some Base_double; sign= None } ->
            Ok { seen with length= Some Length_long }
        | { length= Some Length_long; base= (None | Some Base_int); _ } ->
            Ok { seen with length= Some Length_long_long }
        | _ ->
            bad ()
      end
  | TSpec_void ->
      add_base Base_void
  | TSpec_Bool ->
      add_base Base_bool
  | TSpec_char ->
      add_base Base_char
  | TSpec_int ->
      add_base Base_int
  | TSpec_int128 ->
      add_base Base_int128
  | TSpec_float ->
      add_base Base_float
  | TSpec_double ->
      add_base Base_double
  | TSpec_struct (_, Some (Symbol.Identifier (_, tag)), None) ->
      (* NOTE: we only collect the name of the tag here *)
      add_base (Base_other (Ctype ([], Struct (Symbol.Symbol ("", -1, SD_Id tag)))))
  | TSpec_union (_, Some (Symbol.Identifier (_, tag)), None) ->
      (* NOTE: we only collect the name of the tag here *)
      add_base (Base_other (Ctype ([], Union (Symbol.Symbol ("", -1, SD_Id tag)))))
  | TSpec_name (Symbol.Identifier (_, name)) ->
      let* ty = ctype_of_typedef_name loc name in
      add_base (Base_other ty)
  | TSpec_struct _
  | TSpec_union _
  | TSpec_Complex
  | TSpec_Atomic _
  | TSpec_enum _
  | TSpec_typeof_expr _
  | TSpec_typeof_type _
  | TSpec_auto_type ->
      invalid loc "this type specifier can't be used in a Core program"

(* The type denoted by the specifiers seen (STD §6.7.2#2).
 * NOTE: add_specifier only builds records that denote a type, except for the empty one
 * (e.g. there is no sign and no length when the base is `void`) *)
let ctype_of_seen_specifiers loc (seen: seen_specifiers) : (ctype, error) result =
  let mk_integer ibty =
    match seen.sign with
    | Some Sign_unsigned ->
        Ctype ([], Basic (Integer (Unsigned ibty)))
    | Some Sign_signed | None ->
        Ctype ([], Basic (Integer (Signed ibty))) in
  let mk_floating fty =
    Ctype ([], Basic (Floating (RealFloating fty))) in
  match seen with
  | { sign= None; length= None; base= None } ->
      (* NOTE: this is what '_Atomic(T)' gives: the qualifier and a function declarator *)
      invalid loc "a type specifier is expected (the atomic type specifier '_Atomic(T)' \
        can't be used in a Core program: use the qualifier '_Atomic T')"
  | { base= Some Base_void; _ } ->
      Ok Ctype.void
  | { base= Some Base_bool; _ } ->
      Ok (Ctype ([], Basic (Integer Bool)))
  | { base= Some Base_char; sign= None; _ } ->
      Ok (Ctype ([], Basic (Integer Char)))
  | { base= Some Base_char; sign= Some _; _ } ->
      Ok (mk_integer Ichar)
  | { base= Some Base_int128; _ } ->
      Ok (mk_integer Int128)
  | { base= Some Base_float; _ } ->
      Ok (mk_floating Float)
  | { base= Some Base_double; length= None; _ } ->
      Ok (mk_floating Double)
  | { base= Some Base_double; length= Some _; _ } ->
      Ok (mk_floating LongDouble)
  | { base= Some (Base_other ty); _ } ->
      Ok ty
  | { base= (None | Some Base_int); length; _ } ->
      (* `int` can be omitted when there is a sign or a length *)
      Ok (mk_integer (match length with
        | None                  -> Int_
        | Some Length_short     -> Short
        | Some Length_long      -> Long
        | Some Length_long_long -> LongLong))

(* STD §6.7.2#2 *)
let base_type_of_specifiers loc (specs: cabs_type_specifier list) =
  let* seen =
    List.fold_left (fun acc spec ->
      let* seen = acc in
      add_specifier loc seen spec
    ) (Ok no_specifiers) specs in
  ctype_of_seen_specifiers loc seen

(* the qualifiers, and whether _Atomic was among them *)
let qualifiers_of (tquals: cabs_type_qualifier list) =
  List.fold_left (fun (qs, is_atomic) -> function
    | Q_const    -> ({ qs with const= true }, is_atomic)
    | Q_restrict -> ({ qs with restrict= true }, is_atomic)
    | Q_volatile -> ({ qs with volatile= true }, is_atomic)
    | Q_Atomic   -> (qs, true)
  ) (no_qualifiers, false) tquals

let atomic_if b ty =
  if b then Ctype ([], Atomic ty) else ty

(* A (possibly qualified) type is built from the base type by going through the
 * declarator "inside out" (STD §6.7.6) *)
let rec apply_pointer (qs, ty) = function
  | None ->
      (qs, ty)
  | Some (PDecl (_, tquals, ptr_opt')) ->
      let (ptr_qs, is_atomic) = qualifiers_of tquals in
      apply_pointer (ptr_qs, atomic_if is_atomic (Ctype ([], Pointer (qs, ty))))
        ptr_opt'

let rec apply_abstract loc qs_ty = function
  | AbsDecl_pointer ptr ->
      Ok (apply_pointer qs_ty (Some ptr))
  | AbsDecl_direct (ptr_opt, dabs_decltor) ->
      apply_direct loc (apply_pointer qs_ty ptr_opt) dabs_decltor

and apply_direct_opt loc qs_ty = function
  | None ->
      Ok qs_ty
  | Some dabs_decltor ->
      apply_direct loc qs_ty dabs_decltor

and apply_direct loc (qs, ty) = function
  | DAbs_abs_declarator abs_decltor ->
      apply_abstract loc (qs, ty) abs_decltor
  | DAbs_array (dabs_decltor_opt, ADecl (loc', tquals, is_static, size_opt)) ->
      if not (is_empty tquals) || is_static then
        invalid loc' "qualifiers and 'static' in an array declarator can't be used in \
          a Core program"
      else
        let* n_opt = match size_opt with
          | None ->
              Ok None
          | Some (ADeclSize_expression
              (CabsExpression (_, CabsEconst (CabsInteger_const (str, None)))))
            ->
              (* NOTE: [str] is the decimal printing of an integer (see c_constant in the
                  Core parser) *)
              (match Z.of_string str with
              | n -> Ok (Some n)
              | exception (Invalid_argument _) ->
                  (* NOTE: should not be possible thanks to the parser *)
                  invalid loc' "the integer constant size of an array type was invalid")
          | Some _ ->
              invalid loc' "the size of an array type must be an integer constant in a \
                Core program" in
        (* NOTE: the qualifiers of an array type are the ones of its elements *)
        apply_direct_opt loc (qs, Ctype ([], Array (ty, n_opt))) dabs_decltor_opt
  | DAbs_function (dabs_decltor_opt, Params (params, is_variadic)) ->
      (* NOTE: the qualifiers of the return type are not part of a function type *)
      let* fun_ty =
        match params with
        | [] ->
            (* NOTE: this is `T ()` (ctype.mly gives an empty list of parameters) *)
            if is_variadic then
              invalid loc "a variadic function type needs a parameter"
            else
              Ok (FunctionNoParams ty)
        | [PDeclaration_abs_decl
            ( { storage_classes= []
              ; type_specifiers= [TSpec (_, TSpec_void)]
              ; type_qualifiers= []
              ; function_specifiers= []
              ; alignment_specifiers= [] }, None )]
          ->
            (* `T (void)` *)
            Ok (Function (ty, [], is_variadic))
        | _ ->
            let* param_tys = mapM (parameter loc) params in
            Ok (Function (ty, param_tys, is_variadic)) in
      apply_direct_opt loc (no_qualifiers, Ctype ([], fun_ty)) dabs_decltor_opt

and parameter loc = function
  | PDeclaration_decl _ ->
      invalid loc "a parameter with an identifier can't be used in a Core program"
  | PDeclaration_abs_decl (specifs, abs_decltor_opt) ->
      let* is_register =
        match specifs.storage_classes with
        | [] ->
            Ok false
        | [SC_register] ->
            Ok true
        | _ ->
            invalid loc "this storage-class specifier can't be used in a Core program" in
      if
        not (is_empty specifs.function_specifiers) ||
        not (is_empty specifs.alignment_specifiers)
      then
        invalid loc "function and alignment specifiers can't be used in a Core program"
      else
        let* (qs, ty) =
          qualified_type loc specifs.type_specifiers specifs.type_qualifiers
            abs_decltor_opt in
        Ok (qs, ty, is_register)

and qualified_type loc specs tquals abs_decltor_opt =
  let (qs, is_atomic) = qualifiers_of tquals in
  let* base_ty = base_type_of_specifiers loc specs in
  let base = (qs, atomic_if is_atomic base_ty) in
  match abs_decltor_opt with
  | None ->
      Ok base
  | Some abs_decltor ->
      apply_abstract loc base abs_decltor

(* The Ctype.ctype denoted by a type name. It can't be qualified (there are no
 * qualified Ctype.ctype: qualifiers come with the pointer and function types) *)
let ctype_of_type_name loc (Type_name (specs, tquals, align_specs, abs_decltor_opt)) =
  if not (is_empty align_specs) then
    invalid loc "an alignment specifier can't be used in a Core program"
  else
    let* (qs, ty) = qualified_type loc specs tquals abs_decltor_opt in
    if not (is_no_qualifiers qs) then
      invalid loc "the type is qualified (only the referenced type of a pointer and the \
        parameters of a function can be)"
    else
      Ok ty

let integer_type_of_type_name loc tyname =
  let* ty = ctype_of_type_name loc tyname in
  match ty with
  | Ctype (_, Basic (Integer ity)) ->
      Ok ity
  | _ ->
      invalid loc "an integer type is expected"
