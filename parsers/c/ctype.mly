(* The grammar of C type names (STD §6.7.7), slightly simplified for use by the
 * CN and Core parsers. The C parser still has its own complete version
 *
 * This file is not a complete grammar: it is merged by menhir with the grammar that
 * uses it (see the menhir stanzas of the dune file). It provides the nonterminal
 *   type_name
 * and expects from the grammar it is merged with:
 *   - the tokens: LPAREN RPAREN LBRACK RBRACK STAR COMMA ELLIPSIS, the
 *     keywords of C types (VOID CHAR SHORT INT LONG INT128 FLOAT DOUBLE SIGNED UNSIGNED
 *     BOOL COMPLEX STRUCT UNION ENUM CONST RESTRICT VOLATILE ATOMIC ALIGNAS
 *     TYPEDEF EXTERN STATIC THREAD_LOCAL AUTO REGISTER INLINE NORETURN);
 *   - a public nonterminal NAME (of type string) for identifiers;
 *   - a public nonterminal c_constant (of type Cabs.cabs_constant) for the constants
 *     (in the size of an array type);
 *   - in its OCaml header, the functions [region], [point] and the value [noCursor]
 *     used to build locations.
 *)

%{
open Cerb_frontend
open Cabs

let opt_to_rev_list = function
  | None -> []
  | Some xs -> List.rev xs

let empty_specs =
  { storage_classes= []
  ; type_specifiers= []
  ; type_qualifiers= []
  ; function_specifiers= []
  ; alignment_specifiers= [] }
%}

%type<Symbol.identifier> 
  general_identifier

%type<Cabs.specifiers>
  declaration_specifiers

%type<Cabs.storage_class_specifier>
  storage_class_specifier

%type<Cabs.cabs_type_specifier>
  struct_or_union_specifier

%type<Symbol.identifier option -> (Cabs.struct_declaration list) option -> Lexing.position -> Cabs.cabs_type_specifier>
  struct_or_union

%type<Cabs.cabs_type_specifier list * Cabs.cabs_type_qualifier list>
  specifier_qualifier_list

%type<Cabs.cabs_type_specifier>
  enum_specifier

// %type<Cabs.cabs_type_specifier>
//   atomic_type_specifier

%type<Cabs.cabs_type_qualifier>
  type_qualifier

%type<Cabs.function_specifier>
  function_specifier

%type<Cabs.alignment_specifier>
  alignment_specifier

%type<Cabs.pointer_declarator>
  pointer

%type<Cabs.parameter_declaration>
  parameter_declaration

%type<Cabs.type_name>
  type_name

%type<Cabs.abstract_declarator>
  abstract_declarator

%type<Cabs.direct_abstract_declarator>
  direct_abstract_declarator

%%

(* C type-name grammar *******************************************************)

(* NOTE: This rule is declared early, so that reduce/reduce conflict is
   resolved using it. *)
typedef_name_spec:
| i= NAME
    { TSpec ((region ($startpos, $endpos) noCursor),
             TSpec_name (Identifier (point $startpos, i))) }
;

general_identifier:
 | i= NAME
    { Symbol.Identifier (region ($startpos, $endpos) noCursor, i) }
;

ident_or_constant_as_c_expression:
| id= general_identifier
    { CabsExpression (region ($startpos, $endpos) noCursor, CabsEident id) }
| cst= c_constant
    { CabsExpression (region ($startpos, $endpos) noCursor, CabsEconst cst) }
;

constant_as_c_expression:
| cst= c_constant
    { CabsExpression (region ($startpos, $endpos) noCursor, CabsEconst cst) }
;


declaration_specifiers:
| sc= storage_class_specifier specs= declaration_specifiers?
    { let specs = Option.value specs ~default:empty_specs in
      { specs with storage_classes= sc::specs.storage_classes; } }
| tspec= type_specifier specs= declaration_specifiers?
    { let specs = Option.value specs ~default:empty_specs in
      { specs with type_specifiers= tspec::specs.type_specifiers; } }
| tq= type_qualifier specs= declaration_specifiers?
    { let specs = Option.value specs ~default:empty_specs in
      { specs with type_qualifiers= tq::specs.type_qualifiers; } }
| fs= function_specifier specs= declaration_specifiers?
    { let specs = Option.value specs ~default:empty_specs in
      { specs with function_specifiers= fs::specs.function_specifiers; } }
| als= alignment_specifier specs= declaration_specifiers?
    { let specs = Option.value specs ~default:empty_specs in
      { specs with alignment_specifiers= als::specs.alignment_specifiers; } }
;

storage_class_specifier:
| TYPEDEF
    { SC_typedef }
| EXTERN
    { SC_extern }
| STATIC
    { SC_static }
| THREAD_LOCAL
    { SC_Thread_local }
| AUTO
    { SC_auto }
| REGISTER
    { SC_register }
;

type_specifier:
| VOID
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_void) }
| BOOL
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_Bool) }
| CHAR
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_char) }
| SHORT
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_short) }
| INT
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_int) }
| LONG
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_long) }
| INT128
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_int128) }
| FLOAT
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_float) }
| DOUBLE
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_double) }
| SIGNED
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_signed) }
| UNSIGNED
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_unsigned) }
| COMPLEX
    { TSpec (region ($startpos, $endpos) noCursor, TSpec_Complex) }
// TODO: atomic ?
// | spec= atomic_type_specifier
| spec= struct_or_union_specifier
| spec= enum_specifier
| spec= typedef_name_spec
    { spec }
// TODO: typeof ?
;

struct_or_union_specifier:
| ctor= struct_or_union i= general_identifier
    { ctor (Some i) None $endpos }
;

struct_or_union:
| STRUCT
    { fun x y epos -> TSpec (region ($startpos, epos) noCursor,
                              TSpec_struct (Annot.Attrs [], x, y)) }
| UNION
    { fun x y epos -> TSpec (region ($startpos, epos) noCursor,
                              TSpec_union (Annot.Attrs [], x, y)) }
;

specifier_qualifier_list:
| spec= type_specifier xs_opt= specifier_qualifier_list?
    { match xs_opt with
        | Some (xs, ys) -> (spec :: xs, ys)
        | None -> ([spec], []) }
| tqual= type_qualifier xs_opt= specifier_qualifier_list?
    { match xs_opt with
        | Some (xs, ys) -> (xs, tqual :: ys)
        | None -> ([], [tqual]) }
;

enum_specifier:
| ENUM i= general_identifier
    { TSpec (region ($startpos, $endpos) noCursor,
             TSpec_enum (Some i, None)) }
;

// atomic_type_specifier:
// | ATOMIC LPAREN ty= type_name RPAREN
//     { TSpec (region ($startpos, $endpos) noCursor, TSpec_Atomic ty) }
// ;

type_qualifier:
| CONST
    { Q_const }
| RESTRICT
    { Q_restrict }
| VOLATILE
    { Q_volatile }
| ATOMIC
    { Q_Atomic }
;

function_specifier:
| INLINE
    { FS_inline }
| NORETURN
    { FS_Noreturn }
;

alignment_specifier:
| ALIGNAS LPAREN ty= type_name RPAREN
    { AS_type ty }
| ALIGNAS LPAREN expr= constant_as_c_expression RPAREN
    { AS_expr expr }
;

pointer:
| STAR tquals= type_qualifier_list?
  ptr_decltor= pointer?
    { PDecl (region ($startpos, $endpos) noCursor,
             opt_to_rev_list tquals, ptr_decltor) }
;

type_qualifier_list: (* NOTE: the list is in reverse *)
| tqual= type_qualifier
    { [tqual] }
| tquals= type_qualifier_list tqual= type_qualifier
    { tqual::tquals }
;

parameter_type_list:
| param_decls= parameter_list
    { Params (List.rev param_decls, false) }
| param_decls= parameter_list COMMA ELLIPSIS
    { Params (List.rev param_decls, true) }
;

parameter_list: (* NOTE: the list is in reverse *)
| param_decl= parameter_declaration
    { [param_decl] }
| param_decls= parameter_list COMMA param_decl= parameter_declaration
    { param_decl::param_decls }
;

parameter_declaration:
// NOTE: no parameter declarations with identifiers in CN and Core
// | specifs= declaration_specifiers
//   decltor= declarator_varname
//     { PDeclaration_decl (specifs, LF.cabs_of_declarator decltor) }
| specifs= declaration_specifiers
  abs_decltor_opt= ioption(abstract_declarator)
    { PDeclaration_abs_decl (specifs, abs_decltor_opt) }
;

%public type_name:
| tspecs_tquals= specifier_qualifier_list abs_declr_opt= abstract_declarator?
    { let (tspecs, tquals) = tspecs_tquals in
      Type_name (tspecs, tquals, [], abs_declr_opt) }
;

abstract_declarator:
| ptr_decltor= pointer
    { AbsDecl_pointer ptr_decltor }
| ptr_decltor_opt= ioption(pointer) dabs_decltor= direct_abstract_declarator
    { AbsDecl_direct (ptr_decltor_opt, dabs_decltor) }
;

direct_abstract_declarator:
| LPAREN abs_decltor= abstract_declarator RPAREN
    { DAbs_abs_declarator abs_decltor }
| dabs= array_abstract_declarator
| dabs= function_abstract_declarator
    { dabs }
;

array_abstract_declarator:
| dabs_decltor= ioption(direct_abstract_declarator) LBRACK
  tquals= ioption(type_qualifier_list) expr= ident_or_constant_as_c_expression? RBRACK
    { DAbs_array (dabs_decltor, ADecl (region ($startpos, $endpos) noCursor,
      Option.fold ~none:[] ~some:Fun.id tquals, false,
      Option.map (fun e -> ADeclSize_expression e) expr)) }
;

function_abstract_declarator:
| dabs_decltor= ioption(direct_abstract_declarator) LPAREN
  param_tys_opt = parameter_type_list? RPAREN
    { match param_tys_opt with
      | Some param_tys ->
        DAbs_function (dabs_decltor, param_tys)
      | None ->
        DAbs_function (dabs_decltor, Params ([], false)) }
;
