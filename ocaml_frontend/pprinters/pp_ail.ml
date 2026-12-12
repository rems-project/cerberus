open Lem_pervasives
open Either

open AilSyntax
open Ctype
open GenTypes

open Cerb_colour

open Pp_ail_raw

module P = PPrint

let (!^ ) = P.(!^)
let (^^)  = P.(^^)
let (^/^) = P.(^/^)

let (^^^) x y = x ^^ P.space ^^ y
let comma_list f = P.separate_map (P.comma ^^ P.space) f

let executable_spec = ref false

let with_executable_spec f x =
  let espec = !executable_spec in
  executable_spec := true;
  let r = f x in
  executable_spec := espec;
  r

let precedence = function
  | AilEreg_load _
  | AilEunary (PostfixIncr, _)
  | AilEunary (PostfixDecr, _)
  | AilEcall _
  | AilEmemberof _
  | AilEmemberofptr _
  | AilEanonymous_memberof _
  | AilEanonymous_memberofptr _ -> Some 1

  | AilEunary (Plus, _)
  | AilEunary (Minus, _)
  | AilEunary (Bnot, _)
  | AilEunary (Indirection, _)
  | AilEunary (Address, _) -> Some 2
  
  | AilEbinary (_, Arithmetic Mul, _)
  | AilEbinary (_, Arithmetic Div, _)
  | AilEbinary (_, Arithmetic Mod, _) -> Some 3
  
  | AilEbinary (_, Arithmetic Add, _)
  | AilEbinary (_, Arithmetic Sub, _) -> Some 4
  
  | AilEbinary (_, Arithmetic Shl, _)
  | AilEbinary (_, Arithmetic Shr, _) -> Some 5
  
  | AilEbinary (_, Lt, _)
  | AilEbinary (_, Gt, _)
  | AilEbinary (_, Le, _)
  | AilEbinary (_, Ge, _) -> Some 6
  
  | AilEbinary (_, Eq, _)
  | AilEbinary (_, Ne, _) -> Some 7
  
  | AilEbinary (_, Arithmetic Band, _) -> Some 8
  
  | AilEbinary (_, Arithmetic Bxor, _) -> Some 9
  
  | AilEbinary (_, Arithmetic Bor, _) -> Some 10
  
  | AilEbinary (_, And, _) -> Some 11
  
  | AilEbinary (_, Or, _) -> Some 12
  
  | AilEcond _ -> Some 13
  
  | AilEassign _
  | AilEcompoundAssign _ -> Some 14
  
  | AilEbinary (_, Comma, _) -> Some 15
  
  | _ -> None


let lt_precedence p1 p2 =
  match (p1, p2) with
    | (Some n1, Some n2) -> n1 <= n2
    | _                  -> true



let pp_keyword w      = !^ (ansi_format [Bold; Cyan] w)
let pp_ail_keyword w  = !^ (ansi_format [Bold; Red] w)
let pp_type_keyword w = !^ (ansi_format [Green] w)
let pp_const c        = !^ (ansi_format [Magenta] c)
let pp_comment str    = !^ (ansi_format [Red] str)


let pp_id ?(is_human=false) id = !^ (Pp_symbol.to_string_pretty ~is_human id)
let pp_id_obj id = !^ (ansi_format [Yellow] (Pp_symbol.to_string_pretty id))
let pp_id_label id = !^ (ansi_format [Magenta] (Pp_symbol.to_string_pretty id))
let pp_id_type ?(is_human=false) id = !^ (ansi_format [Green] (Pp_symbol.to_string_pretty ~is_human id))
let pp_id_func id = !^ (ansi_format [Bold; Cyan] (Pp_symbol.to_string_pretty id))


let pp_integer i = P.string (Z.to_string i)


(* -- TYPES -- *)
let pp_storageDuration = function
  | Static    -> pp_keyword "static"
  | Thread    -> pp_keyword "thread"
  | Automatic -> pp_keyword "automatic"


let pp_cond switch str =
  if switch then
    (^^^) (pp_keyword str)
  else
    (^^) P.empty

let pp_qualifiers qs =
  pp_cond qs.const "const" (
    pp_cond qs.restrict "restrict" (
      pp_cond qs.volatile "volatile" P.empty
    )
  )

(* pprint C types in human readable format *)
let pp_qualifiers_human qs =
  let strs =
    (if qs.const then fun z -> "const" :: z else (fun z -> z)) (
      (if qs.restrict then fun z -> "restrict" :: z else (fun z -> z)) (
        (if qs.volatile then fun z -> "volatile" :: z else (fun z -> z)) (
(*          (if qs.atomic then fun z -> "atomic" :: z else (fun z -> z)) *)
            []
        )
      )
    ) in
  P.braces (
    comma_list (!^) strs
  )


let string_of_integerBaseType = function
 | Ichar          -> "char"
 | Short          -> "short"
 | Int_           -> "int"
 | Long           -> "long"
 | LongLong       -> "long long"
 | Int128         -> "__int128"
 | IntN_t n       -> "int" ^ string_of_int n ^ "_t"
 | Int_leastN_t n -> "int_least" ^ string_of_int n ^ "_t"
 | Int_fastN_t n  -> "int_fast" ^ string_of_int n ^ "_t"
 | Intmax_t       -> "intmax_t"
 | Intptr_t       -> "intptr_t"

let macro_string_of_integerBaseType = function
 | Ichar          -> "CHAR"
 | Short          -> "SHRT"
 | Int_           -> "INT"
 | Long           -> "LONG"
 | LongLong       -> "LLONG"
 | Int128         -> "INT128" (* NOTE: GCC/clang do not actually define these macros *)
 | IntN_t n       -> "INT" ^ string_of_int n
 | Int_leastN_t n -> "INT_LEAST" ^ string_of_int n
 | Int_fastN_t n  -> "INT_FAST" ^ string_of_int n
 | Intmax_t       -> "INTMAX"
 | Intptr_t       -> "INTPTR"


let pp_integerType = function
 | Char ->
     pp_type_keyword "char"
 | Bool ->
     pp_type_keyword "_Bool"
 | Signed ((IntN_t _ | Int_leastN_t _ | Int_fastN_t _ | Intmax_t | Intptr_t) as ibty) ->
     pp_type_keyword (string_of_integerBaseType ibty)
 | Unsigned ((IntN_t _ | Int_leastN_t _ | Int_fastN_t _ | Intmax_t | Intptr_t) as ibty) ->
     pp_type_keyword ("u" ^ string_of_integerBaseType ibty)
 | Size_t ->
     pp_type_keyword "size_t"
 | Wchar_t ->
     pp_type_keyword "wchar_t"
 | Wint_t ->
     pp_type_keyword "wint_t"
 | Ptrdiff_t ->
     pp_type_keyword "ptrdiff_t"
 | Ptraddr_t ->
     pp_type_keyword "ptraddr_t"
 | Signed ibty ->
     pp_type_keyword "signed" ^^^ !^ (string_of_integerBaseType ibty)
 | Unsigned ibty ->
     pp_type_keyword "unsigned" ^^^ !^ (string_of_integerBaseType ibty)
 | Enum sym ->
     pp_type_keyword "enum" ^^^ pp_id sym

let macro_string_of_integerType = function
 | Char ->
     "CHAR"
 | Bool ->
     (* NOTE: this doesn't exists in STD, since the min/max values are known *)
     "BOOL"
 | Signed ibty ->
     (macro_string_of_integerBaseType ibty)
 | Unsigned ibty ->
     "U" ^ macro_string_of_integerBaseType ibty
 | Size_t ->
     "SIZE"
 | Wchar_t ->
     "WCHAR"
 | Wint_t ->
     "WINT"
 | Ptrdiff_t ->
     "PTRDIFF"
 | Ptraddr_t ->
     "PTRADDR"
 | Enum sym ->
     (* NOTE: this is hackish, these don't exists in C11 *)
     "ENUM_" ^ Pp_symbol.to_string_pretty sym


let pp_realFloatingType = function
  | Float ->
      pp_type_keyword "float"
  | Double ->
      pp_type_keyword "double"
  | LongDouble ->
      pp_type_keyword "long" ^^^ pp_type_keyword "double"


let pp_floatingType = function
  | RealFloating ft ->
      pp_realFloatingType ft


let pp_basicType = function
  | Integer it ->
      pp_integerType it
  | Floating rft ->
      pp_floatingType rft

(* The declarator (STD §6.7.6, or abstract declarator, STD §6.7.7) being built while
 * going through a type from the derived types down to the base type; we only need to
 * know how it starts. *)
type declarator =
  | Decl_empty
  | Decl_pointer of P.document (* starts with a '*' *)
  | Decl_array of P.document   (* starts with a '[' *)
  | Decl_other of P.document   (* starts with an identifier or a '(' *)

(* NOTE: with [atomic_qualifier], an atomic type is printed with the qualifier form
 * (e.g. `_Atomic int`, `int*_Atomic`) instead of the specifier form `_Atomic(T)`. *)
let pp_ctype_aux ~is_human ?(atomic_qualifier=false) pp_ident_opt qs cty =
  (* [is_atomic]: the type is the operand of an atomic type printed with the qualifier form *)
  let rec aux ?(is_atomic=false) qs (Ctype (annots, ty)) (decl: declarator) : P.document =
    let pp_qualifiers qs =
      pp_qualifiers qs ^^ (if is_atomic then pp_keyword "_Atomic" ^^ P.space else P.empty) in
    let pp_base doc =
      doc ^^
      begin match decl with
        | Decl_empty ->
            P.empty
        | Decl_pointer decl_doc
        | Decl_array decl_doc ->
            decl_doc
        | Decl_other decl_doc ->
            P.space ^^ decl_doc
      end in
    let pp_params params is_variadic =
      P.parens (
        (if params = [] then !^"void" else comma_list (fun (qs, ty, _) -> aux qs ty Decl_empty) params) ^^
        (if is_variadic then P.comma ^^^ P.dot ^^ P.dot ^^ P.dot else P.empty)
      ) in
    (* STD §6.7.6.3: a function declarator (a pointer declarator is first put between parentheses) *)
    let function_declarator ~space params_doc =
      match decl with
        | Decl_empty ->
            Decl_other params_doc
        | Decl_pointer decl_doc ->
            Decl_other (P.parens decl_doc ^^ (if space then P.space else P.empty) ^^ params_doc)
        | Decl_array decl_doc
        | Decl_other decl_doc ->
            Decl_other (decl_doc ^^ params_doc) in
    let annot_doc = if !executable_spec then
      (match annots with 
        | Annot.Atypedef sym :: _ -> Some (pp_id sym)
        | _ -> None)
    else
      None 
    in
    match annot_doc with
      | Some doc ->
          pp_base ((if is_atomic then pp_keyword "_Atomic" ^^ P.space else P.empty) ^^ doc)
      | None ->
          begin match ty with
            | Void ->
                pp_base (pp_qualifiers qs ^^ pp_type_keyword "void")
            | Basic bty ->
                pp_base (pp_qualifiers qs ^^ pp_basicType bty)
            | Array (elem_ty, n_opt) ->
                (* STD §6.7.6.2: an array declarator (a pointer declarator is first put
                 * between parentheses) *)
                let size_doc = P.brackets (P.optional pp_integer n_opt) in
                aux qs elem_ty begin match decl with
                  | Decl_empty ->
                      Decl_array size_doc
                  | Decl_pointer decl_doc ->
                      Decl_other (P.parens decl_doc ^^ size_doc)
                  | Decl_array decl_doc ->
                      Decl_array (decl_doc ^^ size_doc)
                  | Decl_other decl_doc ->
                      Decl_other (decl_doc ^^ size_doc)
                end
            | Function (ret_ty, params, is_variadic) ->
                aux no_qualifiers ret_ty
                  (function_declarator ~space:true (pp_params params is_variadic))
            | FunctionNoParams ret_ty ->
                (* NOTE: no space here, to keep how a pointer to such a function type
                 * was printed *)
                aux no_qualifiers ret_ty
                  (function_declarator ~space:false (P.parens P.empty))
            | Pointer (ref_qs, ref_ty) ->
                aux ref_qs ref_ty (Decl_pointer (P.star ^^ pp_qualifiers qs ^^
                  begin match decl with
                    | Decl_empty ->
                        P.empty
                    | Decl_pointer decl_doc
                    | Decl_array decl_doc ->
                        decl_doc
                    | Decl_other decl_doc ->
                        P.space ^^ decl_doc
                  end))
            | Atomic (Ctype (_, atom_ty) as ty)
              when atomic_qualifier && not is_atomic &&
                   (match atom_ty with Array _ | Function _ | FunctionNoParams _
                    | Atomic _ -> false | _ -> true) ->
                (* NOTE: the excluded types can't be atomic (STD §6.7.2.4#3), and for
                 * them the qualifier form would denote another type *)
                aux ~is_atomic:true qs ty decl
            | Atomic ty ->
                pp_base (
                  pp_qualifiers qs ^^ pp_keyword "_Atomic" ^^
                  P.parens (aux no_qualifiers ty Decl_empty)
                )
            | Struct sym ->
                pp_base
                  (pp_qualifiers qs ^^ pp_keyword "struct" ^^^ pp_id_type ~is_human sym)
            | Union sym ->
                pp_base
                  (pp_qualifiers qs ^^ pp_keyword "union" ^^^ pp_id_type ~is_human sym)
            | Byte ->
                pp_base (pp_qualifiers qs ^^ pp_keyword "byte")
          end
    in
  aux qs cty
    (match pp_ident_opt with Some pp_ident -> Decl_other pp_ident | None -> Decl_empty)

let pp_ctype ?(is_human=false) ?(atomic_qualifier=false) qs ty =
  pp_ctype_aux ~is_human ~atomic_qualifier None qs ty

(* How C types are printed in Core programs (and in memory values, traces, ...): as an
 * unqualified C type name (STD §6.7.7), without colours, the atomic types being printed
 * with the qualifier form. *)
let pp_ctype_core ty =
  Cerb_colour.without_colour (pp_ctype ~atomic_qualifier:true no_qualifiers) ty

let pp_ctype_declaration pp_ident qs ty =
  pp_ctype_aux ~is_human:false (Some pp_ident) qs ty


let rec pp_ctype_human qs (Ctype (_, ty)) =
  let prefix_pp_qs =
    if AilTypesAux.is_unqualified qs then
      P.empty
    else
      pp_qualifiers_human qs ^^ P.space in
  match ty with
    | Void ->
        prefix_pp_qs ^^ !^ "void"
    | Basic bty ->
        prefix_pp_qs ^^ pp_basicType bty
    | Array (elem_ty, n_opt) ->
        (* NOTE: here [qs] is that of the element type *)
        !^ "array" ^^^ P.optional pp_integer n_opt ^^^ !^ "of" ^^^ pp_ctype_human qs elem_ty
    | Function (ret_ty, params, is_variadic) ->
        (* if not (AilTypesAux.is_unqualified qs) then
          Cerb_debug.warn [] (fun () -> "found qualifiers in a function type \
            (Ail invariant violation)"); *)
        !^ (if is_variadic then "variadic function" else "function") ^^^
        P.parens (
          comma_list (fun (param_qs, param_ty, isRegister) ->
            (fun z -> if isRegister then !^ "register" ^^^ z else z)
              (pp_ctype_human param_qs param_ty)
          ) params
        ) ^^^
        !^ "returning" ^^^ pp_ctype_human no_qualifiers ret_ty
    | FunctionNoParams ret_ty ->
        (* if not (AilTypesAux.is_unqualified qs) then
          Cerb_debug.warn [] (fun () -> "found qualifiers in a function type \
            (Ail invariant violation)"); *)
        !^ "function (NOPARAMS)" ^^^
        !^ "returning" ^^^ pp_ctype_human no_qualifiers ret_ty
    | Pointer (ref_qs, ref_ty) ->
        prefix_pp_qs ^^ !^ "pointer to" ^^^ pp_ctype_human ref_qs ref_ty
    | Atomic ty ->
        prefix_pp_qs ^^ !^ "atomic" ^^^ pp_ctype_human no_qualifiers ty
    | Struct tag_sym ->
        prefix_pp_qs ^^ !^ "struct" ^^^ pp_id tag_sym
    | Union tag_sym ->
        prefix_pp_qs ^^ !^ "union" ^^^ pp_id tag_sym
    | Byte ->
        prefix_pp_qs ^^ !^ "byte"

(* -- EXPRESSIONS -- *)
let pp_arithmeticOperator = function
  | Mul  -> P.star
  | Div  -> P.slash
  | Mod  -> P.percent
  | Add  -> P.plus
  | Sub  -> P.minus
  | Shl  -> P.langle ^^ P.langle
  | Shr  -> P.rangle ^^ P.rangle
  | Band -> P.ampersand
  | Bor  -> P.bar
  | Bxor -> P.caret


let pp_binaryOperator = function
  | Arithmetic aop -> pp_arithmeticOperator aop
  | Comma          -> P.comma
  | And            -> P.ampersand ^^ P.ampersand
  | Or             -> P.bar ^^ P.bar
  | Lt             -> P.langle
  | Gt             -> P.rangle
  | Le             -> P.langle ^^ P.equals
  | Ge             -> P.rangle ^^ P.equals
  | Eq             -> P.equals ^^ P.equals
  | Ne             -> P.bang   ^^ P.equals

let pp_unaryOperator = function
  | Plus        -> P.plus
  | Minus       -> P.minus
  | Bnot        -> P.tilde
  | Address     -> P.ampersand
  | Indirection -> P.star
  | PostfixIncr -> P.plus ^^ P.plus
  | PostfixDecr -> P.minus ^^ P.minus


let pp_integerSuffix =
  let to_string = function
    | U   -> "U"
    | UL  -> "UL"
    | ULL -> "ULL"
    | L   -> "L"
    | LL  -> "LL" in
  fun z -> P.string (to_string z)


(* TODO: should reverse the decoding of n *)
let pp_integerConstant = function
  | IConstant (n, basis, suff_opt) ->
      !^ (match basis with
            | Octal       -> String_nat_big_num.string_of_octal n
            | Decimal     -> String_nat_big_num.string_of_decimal n
            | Hexadecimal -> String_nat_big_num.string_of_hexadecimal n
            | Binary      -> String_nat_big_num.string_of_binary n
         )  ^^ (P.optional pp_integerSuffix suff_opt)
  | IConstantMax ity ->
      pp_const (macro_string_of_integerType ity ^ "_MAX")
  | IConstantMin ity ->
      pp_const (macro_string_of_integerType ity ^ "_MIN")


let pp_floatingConstant (str, suff_opt) =
  !^ str ^^
  begin match suff_opt with
    | None -> P.empty
    | Some Fsuf_F -> !^ "f"
    | Some Fsuf_L -> !^ "l"
  end

let pp_characterPrefix pref =
  let to_string = function
    | Pref_L -> "L"
    | Pref_u -> "u"
    | Pref_U -> "U"
  in
  P.string (to_string pref)

let pp_characterConstant (pref_opt, c) =
  (P.optional pp_characterPrefix pref_opt) ^^ P.squotes (!^ c)


let pp_encodingPrefix pref =
  let to_string = function
    | Enc_u8 -> "u8"
    | Enc_u  -> "u"
    | Enc_U  -> "U"
    | Enc_L  -> "L"
  in
  P.string (to_string pref)

let pp_stringLiteral (pref_opt, strs) =
  let strs = List.concat (List.map snd strs) in
  (P.optional pp_encodingPrefix pref_opt) ^^ pp_ansi_format [Green] (fun () -> P.dquotes (!^ (String.concat "" strs)))


let rec pp_constant = function
  | ConstantIndeterminate ty ->
      (* NOTE: this is not in C11 *)
      pp_keyword "indet" ^^ P.parens (pp_ctype no_qualifiers ty)
  | ConstantNull ->
      pp_const "NULL"
  | ConstantInteger ic ->
      pp_integerConstant ic
  | ConstantFloating fc ->
      pp_floatingConstant fc
  | ConstantCharacter cc ->
      pp_characterConstant cc
 | ConstantArray (elem_ty, csts) ->
     P.braces (comma_list (pp_constant ) csts)
 | ConstantStruct (tag_sym, xs) ->
     P.parens (!^ "struct" ^^^ pp_id tag_sym) ^^ P.braces (
       comma_list (fun (memb_ident, cst) ->
         P.dot ^^ !^ (Ctype.string_of_member_designator memb_ident) ^^ P.equals ^^^ pp_constant cst
       ) xs
     )
 | ConstantUnion (tag_sym, memb_ident, cst) ->
     P.parens (!^ "union" ^^^ pp_id tag_sym) ^^ P.braces (P.dot ^^ !^ (Ctype.string_of_member_designator memb_ident) ^^ P.equals ^^^ pp_constant cst)
  | ConstantPredefined PConstantFalse ->
      pp_keyword "false"
  | ConstantPredefined PConstantTrue ->
      pp_keyword "true"
 
let pp_ail_builtin = function
  | AilBatomic b ->
    begin match b with
      | AilBAthread_fence -> !^"atomic_thread_fence"
      | AilBAstore -> !^"atomic_store_explicit"
      | AilBAload -> !^"atomic_load_explicit"
      | AilBAexchange -> !^"atomic_exchange_explicit"
      | AilBAcompare_exchange_strong -> !^"atomic_compare_exchange_strong_explicit"
      | AilBAcompare_exchange_weak -> !^"atomic_compare_exchange_weak_explicit"
      | AilBAfetch_key -> !^"atomic_fetch_key_explicit"
    end
  | AilBlinux b ->
    begin match b with
      | AilBLfence -> !^"linux_fence"
      | AilBLread -> !^"linux_read"
      | AilBLwrite -> !^"linux_write"
      | AilBLrmw -> !^"linux_rmw"
    end
  | AilBcopy_alloc_id ->
      !^"copy_alloc_id"
  | AilBCHERI str ->
      !^ str

let pp_alignment = function
  | AlignInteger n ->
      pp_keyword "_Alignas" ^^ P.parens (!^ (String_nat_big_num.string_of_decimal n))
  | AlignType ty ->
      pp_keyword "_Alignas" ^^ P.parens (pp_ctype no_qualifiers ty)

let pp_alignment_opt align_opt =
  P.optional (fun align -> pp_alignment align ^^ P.space) align_opt

let pp_offsetof_member_designator pp_expression desig =
  let pp_offsetof_member_designator_elem = function
  | Desig_array0 e -> P.brackets (pp_expression e)
  | Desig_member0 ident -> P.dot ^^ Pp_symbol.pp_identifier ident
  in
  Pp_symbol.pp_identifier desig.desig_head ^^
  P.concat_map pp_offsetof_member_designator_elem desig.desig_path

let rec pp_expression_aux mk_pp_annot a_expr =
  let pp_ctype qs ty = pp_ctype qs ty in
  let rec pp p (AnnotatedExpression (annot, strs, loc, expr)) =
    let p' = precedence expr in
    let pp z = P.group (pp p' z) in
    (if lt_precedence p' p then fun z -> z else P.parens)
      (mk_pp_annot annot (match expr with
        | AilEunary (PostfixIncr as o, e)
        | AilEunary (PostfixDecr as o, e) ->
            pp e ^^ pp_unaryOperator o
        | AilEunary (Bnot, e) ->
              P.tilde ^^ pp e
        | AilEunary (o, e) ->
            pp_unaryOperator o ^^ pp e
        | AilEbinary (e1, (Comma as o), e2) ->
            pp e1 ^^ pp_binaryOperator o ^^ P.space ^^ pp e2
        | AilEbinary (e1, o, e2) ->
              pp e1 ^^^ pp_binaryOperator o ^^^ pp e2
        | AilEassign (e1, e2) ->
            pp e1 ^^^ P.equals ^^^ pp e2
        | AilEreg_load r ->
            !^("r" ^ string_of_int r)
        | AilEbmc_assume e ->
            !^ "__bmc_assume" ^^ P.parens (pp e)
        | AilEcompoundAssign (e1, o, e2) ->
            pp e1 ^^^ pp_arithmeticOperator o ^^ P.equals ^^^ pp e2
        | AilEcond (e1, None, e3) ->
            P.group (pp e1 ^^^ P.qmark ^^ P.colon ^^^ pp e3)
        | AilEcond (e1, Some e2, e3) ->
            P.group (pp e1 ^^^ P.qmark ^^^ pp e2 ^^^ P.colon ^^^ pp e3)
        | AilEcast (qs, ty, e) ->
            if !Cerb_debug.debug_level > 5 then
              (* printing the types in a human readable format *)
              P.parens (pp_ctype_human qs ty) ^^^ pp e
            else
              P.parens (pp_ctype qs ty) ^^^ pp e
        | AilEcall (e, es) ->
            pp e ^^ P.parens (comma_list pp es)
        | AilEassert e ->
            !^ "assert" ^^ P.parens (pp e)
        | AilEoffsetof (ty, desig) ->
            !^ "offsetof" ^^ P.parens (pp_ctype no_qualifiers ty ^^ P.comma ^^^
            pp_offsetof_member_designator pp desig)
        | AilEarray (_, ty, e_opts) ->
            let f i e_opt =
              P.brackets (!^ (string_of_int i)) ^^ P.equals ^^^
              Option.(value (map pp e_opt) ~default:(!^ "_")) in
            P.braces (P.separate (P.comma ^^ P.space) (List.mapi f e_opts))
        | AilEstruct (tag_sym, xs) ->
              P.parens (!^ "struct" ^^^ pp_id tag_sym) ^^ P.braces (
                comma_list (function (memb, e_opt) ->
                  P.dot ^^ !^ (Ctype.string_of_member_designator memb) ^^ P.equals ^^^
                  Option.(value (map pp e_opt) ~default:(!^ "_"))
                ) xs
              )
        | AilEunion (tag_sym, memb_ident, e_opt) ->
            P.parens (!^ "union" ^^^ pp_id tag_sym) ^^ P.braces (
              P.dot ^^ !^ (Ctype.string_of_member_designator memb_ident) ^^ P.equals ^^^ (function None -> !^ "_" | Some e -> pp e) e_opt
            )
        | AilEcompound (align_opt, qs, ty, e) ->
            P.parens (pp_alignment_opt align_opt ^^ pp_ctype qs ty) ^^ P.braces (pp e)
        | AilEbuiltin b ->
            pp_ail_builtin b
        | AilEstr lit ->
            pp_stringLiteral lit
        | AilEconst c ->
            pp_constant c
        | AilEident x ->
            pp_id x
        | AilEsizeof (qs, ty) ->
            if !Cerb_debug.debug_level > 5 then
              (* printing the types in a human readable format *)
              pp_keyword "sizeof" ^^ P.parens (pp_ctype_human qs ty)
            else
              pp_keyword "sizeof" ^^ P.parens (pp_ctype qs ty)
        | AilEsizeof_expr e ->
            pp_keyword "sizeof" ^^^ pp e
        | AilEalignof (qs, ty) ->
            if !Cerb_debug.debug_level > 5 then
              (* printing the types in a human readable format *)
              pp_keyword "_Alignof" ^^ P.parens (pp_ctype_human qs ty)
            else
              pp_keyword "_Alignof" ^^ P.parens (pp_ctype qs ty)
        | AilEmemberof (e, ident) ->
            pp e ^^ P.dot ^^ Pp_symbol.pp_identifier ident
        | AilEanonymous_memberof (e, n) ->
            (* not C syntax: an anonymous structure or union member *)
            pp e ^^ P.dot ^^ !^ (Ctype.string_of_member_designator (Ctype.Member_anonymous n))
        | AilEanonymous_memberofptr (e, n) ->
            pp e ^^ (!^ "->") ^^ !^ (Ctype.string_of_member_designator (Ctype.Member_anonymous n))
        | AilEmemberofptr (e, ident) ->
            (*TODO: do the parenthesis thing with the precedence function instead... *)
            let ptr_var = pp e in
            let pre = 
              match e with 
              | AnnotatedExpression (_, _, _, AilEcast _) -> P.parens ptr_var
              | _ -> ptr_var
            in
            pre ^^ (!^ "->") ^^ Pp_symbol.pp_identifier ident
        | AilEannot (_, e) ->
            !^ "/* annot */" ^^^ pp e
        | AilEnull e ->
            !^ "/* null_pointer_constant */" ^^^ P.parens (pp e)
        | AilEva_start (e, sym) ->
            pp_keyword "va_start" ^^ P.parens (pp e ^^ P.comma ^^^ pp_id sym)
        | AilEva_copy (e1, e2) ->
            pp_keyword "va_copy" ^^ P.parens (pp e1 ^^ P.comma ^^^ pp e2)
        | AilEva_arg (e, ty) ->
            pp_keyword "va_arg" ^^ P.parens (pp e ^^ P.comma ^^^ pp_ctype no_qualifiers ty)
        | AilEva_end e ->
            pp_keyword "va_end" ^^ P.parens (pp e)
        | AilErvalue e ->
            pp_ail_keyword "rvalue" ^^ P.parens (pp e)
        | AilEarray_decay e ->
            pp_ail_keyword "array_decay" ^^ P.parens (pp e)
        | AilEfunction_decay e ->
            pp_ail_keyword "function_decay" ^^ P.parens (pp e)
        | AilEatomic e ->
            pp_ail_keyword "atomic" ^^ P.parens (pp e)
        | AilEprint_type e ->
              pp_ail_keyword "__cerb_printtype" ^^ P.parens (pp e)
        | AilEgcc_statement (bs, ss) ->
            P.parens (pp_statement_aux mk_pp_annot ~bs:[] (mk_statement Cerb_location.unknown (AilSblock (bs, ss))))
        | AilElabel_addressGNU sym ->
          P.ampersand ^^ P.ampersand ^^ pp_id_label sym
        | AilEinvalid _ ->
            pp_ail_keyword "INVALID"
      )) in
  pp None a_expr


and pp_statement_aux pp_annot ~bs {attrs= Annot.Attrs attrs; node; _} =
  let pp_expression_aux pp_annot e = pp_expression_aux pp_annot e in
  let pp_statement ?(bs=bs) ?(is_control=false) stmt =
    begin match stmt.node with
      | AilSblock _ ->
          P.empty
      | _ ->
          if is_control then
            P.break 1 ^^ P.blank 2
          else
            P.empty
    end ^^
    pp_statement_aux pp_annot ~bs stmt in
  match node with
    | AilSskip ->
        P.semi
    | AilSexpr e ->
        pp_expression_aux pp_annot e ^^ P.semi
    | AilSblock ([], []) ->
        P.lbrace ^^ P.rbrace
    | AilSblock ([], ss) ->
        P.lbrace ^^ P.nest 2 (
          P.break 1 ^^ (P.separate_map (P.break 1) (fun s -> pp_statement ~bs s) ss)
        ) ^^ (if List.length ss > 0 then P.break 1 else P.empty) ^^
        P.rbrace
    | AilSblock (bindings, ss) ->
        let block =
          P.separate_map (P.break 1) (pp_statement ~bs:(bindings@bs)) ss in
        P.lbrace ^^ P.nest 2 (P.break 1 ^^ block) ^^
        (if List.length ss > 0 then P.break 1 else P.empty) ^^ P.rbrace
    | AilSif (e, s1, s2) ->
        pp_keyword "if" ^^^ P.parens (pp_expression_aux pp_annot e) ^^^
          pp_statement ~is_control:true s1 ^/^
        pp_keyword "else" ^^^
          pp_statement ~is_control:true s2
    | AilSwhile (e, s, _) ->
        pp_keyword "while" ^^^ P.parens (pp_expression_aux pp_annot e) ^^^ pp_statement ~is_control:true s
    | AilSdo (s, e, _) ->
        pp_keyword "do" ^^^ pp_statement ~is_control:true s ^^^ pp_keyword "while" ^^^ P.parens (pp_expression_aux pp_annot e) ^^ P.semi
    | AilSbreak ->
        pp_keyword "break" ^^ P.semi
    | AilScontinue ->
        pp_keyword "continue" ^^ P.semi
    | AilSreturnVoid ->
        pp_keyword "return" ^^ P.semi
    | AilSreturn e ->
          pp_keyword "return" ^^^ pp_expression_aux pp_annot e ^^ P.semi
    | AilSswitch (e, s) ->
        pp_keyword "switch" ^^^ P.parens (pp_expression_aux pp_annot e) ^/^ pp_statement ~is_control:true s
    | AilScase (n, s) ->
        if !executable_spec then
          (* TODO(Rini): this is very brittle *)
          let case_str = match (List.nth attrs 0).attr_id with
            | Identifier (_, str) -> str in
          pp_keyword "case" ^^^ !^ case_str ^^ P.colon ^/^ pp_statement s
        else
          pp_keyword "case" ^^^ !^ (Z.to_string n) ^^ P.colon ^/^ pp_statement s
    | AilScase_rangeGNU (n1, n2, s) ->
        pp_keyword "case" ^^^ !^ (Z.to_string n1 ^ " ... " ^ Z.to_string n2) ^^ P.colon ^/^ pp_statement s
    | AilSdefault s ->
        pp_keyword "default" ^^ P.colon ^/^ pp_statement s
    | AilSlabel (l, s, _) ->
        pp_id_label l ^^ P.colon ^/^ pp_statement s
    | AilSgoto l ->
        pp_keyword "goto" ^^^ pp_id_label l ^^ P.semi
    | AilSdeclaration [] ->
        pp_comment "// empty decl"
    | AilSdeclaration defs ->
        comma_list (fun (id, e_opt) ->
          begin match List.assoc_opt id bs with
            | Some (_, align_opt, qs, ty) ->
                pp_alignment_opt align_opt ^^
                pp_ctype_declaration (pp_id_obj id) qs ty
            | None ->
                !^ "BINDING_NO_FOUND"
          end
          (*pp_id_obj id*) ^^ P.optional (fun e -> P.space ^^ P.equals ^^^ pp_expression_aux pp_annot e) e_opt
      ) defs ^^
      P.semi
    | AilSasm asm ->
        (* GCC extended assembly *)
        let pp_str str = P.dquotes (!^ str) in
        let pp_operand op =
          P.optional (fun ident -> P.brackets (Pp_symbol.pp_identifier ident) ^^ P.space)
            op.asm_operand_name ^^
          pp_str op.asm_operand_constraint ^^^
          P.parens (pp_expression_aux pp_annot op.asm_operand_expr) in
        let d_quals =
          List.filter_map (fun (b, str) -> if b then Some (pp_keyword str) else None)
            [ (asm.asm_is_volatile, "volatile")
            ; (asm.asm_is_inline, "inline")
            ; (asm.asm_is_goto, "goto") ] in
        let pp_sections =
          match asm.asm_extended with
          | None -> P.empty
          | Some ext ->
              P.space ^^ P.colon ^^^ comma_list pp_operand ext.asm_outputs ^^
              P.space ^^ P.colon ^^^ comma_list pp_operand ext.asm_inputs ^^
              P.space ^^ P.colon ^^^ comma_list pp_str ext.asm_clobbers ^^
              (if asm.asm_is_goto then
                P.space ^^ P.colon ^^^ comma_list pp_id_label ext.asm_labels
              else
                P.empty) in
        pp_keyword "asm" ^^
        (match d_quals with [] -> P.empty | _ -> P.space ^^ P.separate P.space d_quals)
        ^^^ P.parens (pp_str asm.asm_template ^^ pp_sections) ^^ P.semi
    | AilSpar ss ->
        P.lbrace ^^ P.lbrace ^^ P.lbrace ^^ P.nest 2 (
          P.break 1 ^^ P.separate_map (P.break 1 ^^ !^ "|||" ^^ P.break 1) (fun s -> pp_statement ~bs s) ss
        ) ^/^ P.rbrace ^^ P.rbrace ^^ P.rbrace
    | AilSreg_store (r, e) ->
        !^("r" ^ string_of_int r) ^^^ P.equals ^^^ pp_expression_aux pp_annot e ^^ P.semi

    | AilSmarker (_, s) ->
        pp_comment "// marker" ^^ P.break 1 ^^
        pp_statement s


let pp_static_assertion pp_annot (e, lit) =
  pp_keyword "_Static_assert" ^^ P.parens (pp_expression_aux pp_annot e ^^ P.comma ^^^ pp_stringLiteral lit)

let pp_alignment = function
  | AlignInteger n ->
      pp_keyword "_Alignas" ^^ P.parens (!^ (String_nat_big_num.string_of_decimal n))
  | AlignType ty ->
      pp_keyword "_Alignas" ^^ P.parens (pp_ctype no_qualifiers ty)

(* the declarator name of a member (none for an anonymous structure or union member) *)
let pp_member_name = function
  | Some ident -> Pp_symbol.pp_identifier ident
  | None -> P.empty

(* the name (none for an anonymous structure or union, and for an unnamed bit-field), the
   alignment and the width (for a bit-field) of a member *)
let destruct_member_kind = function
  | Ctype.Named_member (ident, align_opt) ->
      (Some ident, align_opt, None)
  | Ctype.Anonymous_member align_opt ->
      (None, align_opt, None)
  | Ctype.Bitfield_member (ident_opt, width) ->
      (ident_opt, None, Some width)

let pp_member_declaration membr =
  let (ident_opt, align_opt, width_opt) = destruct_member_kind membr.Ctype.memb_kind in
  P.optional (fun align -> pp_alignment align ^^ P.space) align_opt ^^
  pp_ctype_declaration (pp_member_name ident_opt) membr.Ctype.memb_qs membr.Ctype.memb_ty ^^
  P.optional (fun width -> P.space ^^ P.colon ^^^ pp_integer width) width_opt

let pp_tag_definition (tag, (_, Annot.Attrs attrs, def)) =
  match def with
    | StructDef (ident_qs_tys, flexible_opt) ->
        pp_keyword "struct" ^^^ pp_id_type tag ^^^ P.braces (
          P.nest 2 (
            P.break 1 ^^
            P.separate_map (P.semi ^^ P.break 1) pp_member_declaration ident_qs_tys
          ) ^^ P.semi ^^ P.break 1 ^^
          P.optional (fun (FlexibleArrayMember (_, ident, qs, elem_ty)) ->
            P.blank 2 ^^ pp_ctype_declaration (Pp_symbol.pp_identifier ident) qs (Ctype ([], Array (elem_ty, None))) ^^ P.semi ^^ P.break 1
          ) flexible_opt
          ) ^^ P.semi
    | UnionDef ident_qs_tys ->
        let s (Symbol.Identifier (_,s)) = s in
        let is_enum = match attrs with 
          | [] -> false
          | attr :: _ -> 
            let str = s attr.attr_id in 
            String.equal str "enum"
        in
        if !executable_spec && is_enum then
          (* TODO(Rini): this is wrong *)
          pp_keyword "enum" ^^^ pp_id_type tag ^^^ P.braces (
            P.nest 2 (
              P.break 1 ^^
              P.separate_map (P.comma ^^ P.break 1) (fun membr ->
                let (ident_opt, align_opt, _) = destruct_member_kind membr.Ctype.memb_kind in
                P.optional (fun align -> pp_alignment align ^^ P.space) align_opt ^^
                pp_member_name ident_opt
              ) ident_qs_tys
            ) ^^ P.break 1
          ) ^^ P.semi
        else
          pp_keyword "union" ^^^ pp_id_type tag ^^^ P.braces (
            P.nest 2 (
              P.break 1 ^^
              P.separate_map (P.semi ^^ P.break 1) pp_member_declaration ident_qs_tys
            ) ^^ P.semi ^^ P.break 1
          ) ^^ P.semi


(* Extracted into separate function for use in executable spec printing*)
let pp_function_prototype sym decl = match decl with
| Decl_object _ -> assert false
| Decl_function fdecl ->
  let ret_ty = fdecl.fdecl_return in
  let (params, is_variadic, has_proto) =
  match fdecl.fdecl_params with
    | FunParams_prototype (params, is_variadic) -> (params, is_variadic, true)
    | FunParams_no_prototype params -> (params, false, false)
    | FunParams_no_information -> ([], false, false) in
  (fun k -> if fdecl.fdecl_is_inline then !^ "inline" ^^^ k else k) (
      (fun k -> if fdecl.fdecl_is_Noreturn then !^ "_Noreturn" ^^^ k else k) (
        let args = P.parens
          (if List.length params = 0
            then !^ "void"
            else (comma_list
              (fun (qs, ty, isRegister) ->
                if !Cerb_debug.debug_level > 5 then
                  (* printing the types in a human readable format *)
                  P.parens
                    ((fun z -> if isRegister then !^"register" ^^^ z else z)
                       (pp_ctype_human qs ty))
                else
                  pp_ctype qs ty)
              params)
           ^^
           if is_variadic then
             P.comma ^^^ P.dot ^^ P.dot ^^ P.dot
           else
             P.empty)
      in
      if !Cerb_debug.debug_level > 5 then
        (* printing the types in a human readable format *)
        pp_ctype_human no_qualifiers ret_ty ^^^ pp_id_func sym
      else (
        let is_func_ptr =
          let rec aux ct =
            match ct with
            | Ctype (_, Pointer (_, Ctype (_, Function _)))
            | Ctype (_, Pointer (_, Ctype (_, FunctionNoParams _))) ->
              true
            | Ctype (_, Pointer (_, ct')) -> aux ct'
            | _ -> false
          in
          aux ret_ty
        in
        if is_func_ptr then
          pp_ctype_declaration
            (pp_id_func
               (Symbol.fresh_pretty
                  (Pp_symbol.to_string_pretty ~is_human:false sym
                   ^ Pp_utils.to_plain_pretty_string args)))
            no_qualifiers
            ret_ty
          ^^ P.semi
        else
          pp_ctype_declaration (pp_id_func sym) no_qualifiers ret_ty ^^ args ^^ P.semi
        )
      )
    )

let pp_program_aux pp_annot (startup, sigm) =
(*  isatty := false; (*TODO: Unix.isatty Unix.stdout;*) *)
  (* Static assertions *)
  begin match sigm.static_assertions with
    | [] ->
        P.empty
    | xs ->
        if !executable_spec then
          P.empty
        else
          P.separate_map (P.break 1 ^^ P.break 1) (pp_static_assertion pp_annot) xs ^^ P.break 1 ^^ P.break 1 ^^ P.break 1
  end ^^
  
  (* Tag declarations *)
  begin match Pmap.bindings_list sigm.tag_definitions with
    | [] ->
        P.empty
    | xs ->
        if !executable_spec then
          P.empty
        else
          P.separate_map (P.break 1 ^^ P.break 1) pp_tag_definition xs ^^ P.break 1 ^^ P.break 1 ^^ P.break 1
  end ^^
  
  P.separate_map (P.break 1 ^^ P.hardline) (fun (sym, (_, _, decl)) ->
    match decl with
      | Decl_object (sd, align_opt, qs, ty) ->
          (* first pprinting in comments, some human-readably declarations *)
          (* TODO: colour hack *)
        
          let comment = if !executable_spec then P.empty else
          (pp_ansi_format [Red] (
            fun () ->
              !^ "// declare" ^^^ pp_id sym ^^^ !^ "as" ^^^ (pp_ctype_human qs ty) ^^
              P.optional (fun align -> pp_alignment align ^^ P.space) align_opt
          ) ^^
          P.hardline)
          in
          comment ^^
          
          (if !Cerb_debug.debug_level > 5 then
            (* printing the types in a human readable format *)
            pp_id_obj sym ^^ P.colon ^^^ P.parens (pp_ctype_human qs ty)
          else
            pp_ctype_declaration (pp_id_obj sym) qs ty) ^^
          
          P.optional (fun e ->
            P.space ^^ P.equals ^^^ pp_expression_aux  pp_annot e
          ) (List.assoc_opt sym sigm.object_definitions) ^^ P.semi
      
      | Decl_function fdecl ->
        let ret_ty = fdecl.fdecl_return in
        let (params, is_variadic, has_proto) =
        match fdecl.fdecl_params with
          | FunParams_prototype (params, is_variadic) -> (params, is_variadic, true)
          | FunParams_no_prototype params -> (params, false, false)
          | FunParams_no_information -> ([], false, false) in
          (* first pprinting in comments, some human-readably declarations *)
          (* TODO: colour hack *)
          let pre = if !executable_spec then
            P.empty
          else
            pp_ansi_format [Red] (fun () ->
              !^ "// declare" ^^^ pp_id sym ^^^
              (if has_proto then !^ "WITH PROTO " else P.empty) ^^
              !^ "as" ^^^ pp_ctype_human no_qualifiers (ctype_of_function_declaration [] fdecl)
            ) ^^ P.hardline
          in
          pre ^^
            (match List.assoc_opt sym sigm.function_definitions with
              | Some (_, _, _, param_syms, stmt) ->
                ((fun k -> if fdecl.fdecl_is_inline then !^ "inline"    ^^^ k else k) (
                  (fun k -> if fdecl.fdecl_is_Noreturn then !^ "_Noreturn" ^^^ k else k) (
                    let args =
                      P.parens
                        (if List.length params = 0
                          then !^ "void"
                          else
                          (comma_list
                              (fun (sym, (qs, ty, isRegister)) ->
                                  if !Cerb_debug.debug_level > 5 then
                                    (* printing the types in a human readable format *)
                                    pp_id_obj sym
                                    ^^ P.colon
                                    ^^^ P.parens
                                          ((fun z ->
                                              if isRegister then !^"register" ^^^ z else z)
                                            (pp_ctype_human qs ty))
                                  else
                                    pp_ctype_declaration (pp_id_obj sym) qs ty)
                              (List.combine param_syms params)
                            ^^
                            if is_variadic then
                              P.comma ^^^ P.dot ^^ P.dot ^^ P.dot
                            else
                              P.empty))
                    in
                    (if !Cerb_debug.debug_level > 5 then
                      (* printing the types in a human readable format *)
                      pp_ctype_human no_qualifiers ret_ty ^^^ pp_id_func sym
                    else (
                      let is_func_ptr =
                        let rec aux ct =
                          match ct with
                          | Ctype (_, Pointer (_, Ctype (_, Function _)))
                          | Ctype (_, Pointer (_, Ctype (_, FunctionNoParams _))) ->
                            true
                          | Ctype (_, Pointer (_, ct')) -> aux ct'
                          | _ -> false
                        in
                        aux ret_ty
                      in
                      if is_func_ptr then
                        pp_ctype_declaration
                          (pp_id_func
                              (Symbol.fresh_pretty
                                (Pp_symbol.to_string_pretty ~is_human:false sym
                                  ^ Pp_utils.to_plain_pretty_string args)))
                          no_qualifiers
                          ret_ty
                      else
                        pp_ctype_declaration (pp_id_func sym) no_qualifiers ret_ty ^^ args))
                    ^^^ P.break 1
                    ^^ pp_statement_aux ~bs:[] pp_annot stmt
                  )
                )
              )
              | None -> pp_function_prototype sym decl
            )
          )
     sigm.declarations ^^ P.hardline




let rec pp_genIntegerType = function
  | Concrete ity ->
      pp_integerType ity
  | SizeT ->
      !^ "size_t"
  | PtrdiffT ->
      !^ "ptrdiff_t"
  | PtraddrT ->
      !^ "ptraddr_t"
  | Unknown iCst ->
      !^ "unknown constant" ^^^ P.brackets (pp_integerConstant iCst)
  | Promote gity ->
      !^ "integer promotion of" ^^^ P.brackets (pp_genIntegerType gity)
  | Usual (gity1, gity2) ->
      !^ "usual arithmetic conversions with type" ^^^ P.brackets (pp_genIntegerType gity1 ^^^ !^"and" ^^^ pp_genIntegerType gity2)

let pp_genBasicType = function
  | GenInteger gity ->
      pp_genIntegerType gity
  | GenFloating fty ->
      pp_floatingType fty

let rec pp_genType = function
  | GenVoid ->
      !^ "void"
  | GenBasic gbty ->
      pp_genBasicType gbty
  | GenArray (ty, n_opt) ->
      !^ "array" ^^^ P.optional pp_integer n_opt ^^^ !^ "of" ^^^ pp_ctype ~is_human:true no_qualifiers ty
  | GenFunction (ty, params, is_variadic) ->
      (* TODO: maybe add parameters *)
      !^ "function returning" ^^^ pp_ctype ~is_human:true no_qualifiers ty
  | GenFunctionNoParams ty ->
      !^ "function (NO PARAMS) returning" ^^^ pp_ctype ~is_human:true no_qualifiers ty
  | GenPointer (ref_qs, ref_ty) ->
      pp_ctype ~is_human:true no_qualifiers (Ctype ([], Pointer (ref_qs, ref_ty)))
  | GenStruct tag_sym ->
      !^ "struct" ^^^ pp_id ~is_human:true tag_sym
  | GenUnion tag_sym ->
      !^ "union" ^^^ pp_id ~is_human:true tag_sym
  | GenAtomic gty ->
      !^ "atomic" ^^^ pp_genType gty
  | GenByte ->
      !^ "byte"

let pp_genTypeCategory = function
 | GenLValueType (qs, ty, isRegister) ->
    if !executable_spec then 
      pp_qualifiers qs ^^^ pp_ctype_raw ty
    else
     !^ "GenLValueType" ^^ P.brackets (
       pp_qualifiers qs ^^ P.comma ^^^ pp_ctype_raw ty ^^ P.comma ^^^ !^ (if isRegister then "true" else "false")
     )
 | GenRValueType gty ->
  if !executable_spec then 
    pp_genType gty
  else
     !^ "GenRValueType" ^^ P.brackets (pp_genType gty)

let pp_expression e = pp_expression_aux (fun _ d -> d) e
let pp_statement ?(bs=[]) s = pp_statement_aux (fun _ d -> d) ~bs s



let _pp_annot gtc doc =
  match gtc with
    | GenLValueType (qs, ty, isRegister) ->
        failwith "WIP"
    | GenRValueType gty ->
        P.parens (!^ "/*" ^^^ pp_genType gty ^^^ !^ "*/" ^^^ doc)

let filter_external_decl (id, sigma) =
  let pred (_, (loc, _, _)) = Cerb_location.from_main_file loc in
  (id, { sigma with declarations = List.filter pred sigma.declarations} )

let pp_program ~show_include ail_prog =
  let filtered_ail_prog = if show_include then ail_prog else filter_external_decl ail_prog in
  pp_program_aux (fun _ doc -> doc) filtered_ail_prog

(* For debugging: prints all the type annotations *)
let pp_program_with_annot =
  pp_program_aux (fun gtc doc -> P.braces (pp_genTypeCategory gtc) ^^ P.brackets doc)


let pp_id_only (Symbol.Identifier (_,n)) = P.string n
let pp_attr_arg (_, arg, _) = P.dquotes (P.string arg)
let pp_attr_args args = P.parens (P.separate_map P.comma pp_attr_arg args)


let pp_attribute a = 
  P.optional (fun ns -> pp_id_only ns ^^ P.colon ^^ P.colon) a.Annot.attr_ns  ^^ 
    pp_id_only a.Annot.attr_id ^^^ pp_attr_args a.Annot.attr_args

let pp_attributes (Annot.Attrs attrs) = 
  match attrs with
  | [] -> P.empty
  | _ -> P.brackets (P.brackets (P.separate_map P.comma pp_attribute attrs))
