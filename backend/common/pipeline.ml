open Cerb_frontend
open Cerb_diagnostic

(* Pipeline *)

let ( let* )   = Result.bind
let ( >>= )    = Result.bind
let (<$>)      = Exception.except_fmap

let run_pp fout_opt doc =
  let (is_fout, oc) =
    match fout_opt with
    | Some filename -> true, Stdlib.open_out filename
    | None -> false, Stdlib.stdout in
  let saved = !Cerb_colour.do_colour in
  Cerb_colour.do_colour := not is_fout;
  let term_col = match Cerb_util.terminal_size () with
  | Some (_, col) -> col
  | _ -> 80 in
  PPrint.ToChannel.pretty 1.0 term_col oc doc;
  if is_fout then
    close_out oc;
  Cerb_colour.do_colour := saved

(* The path to the Core standard library *)
let core_stdlib_path () =
  Cerb_runtime.in_runtime "libcore"

(* == load the Core standard library ================================================== *)
let load_core_stdlib () =
  let filename =
      if Switches.(has_switch SW_inner_arg_temps) then
        "std_inner_arg_temps.core"
      else
        "std.core" in
  let filepath = Filename.concat (core_stdlib_path ()) filename in
  if not (Sys.file_exists filepath) then
    fatal @@
      "couldn't find the Core standard library file\n (looked at: `" ^ filepath ^ "')."
  else
    Core_parser_driver.parse_stdlib filepath >>= function
    | Core_parser_util.Rstd (ailnames, std_funs) ->
      Result.ok (ailnames, std_funs)
    | _ ->
      fatal "while parsing the Core stdlib, the parser didn't recognise it as a stdlib."

(* == load the implementation file ==================================================== *)
let load_core_impl core_stdlib impl_name =
  let iname = Filename.concat (core_stdlib_path ()) ("impls/" ^ impl_name ^ ".impl") in
  if not (Sys.file_exists iname) then
    fatal ("couldn't find the implementation file\n (looked at: `" ^ iname ^ "').")
  else
    match Core_parser_driver.parse core_stdlib iname with
    | Result.Ok (Core_parser_util.Rimpl impl_map) ->
      Result.ok impl_map
    | _ ->
      fatal "while parsing the Core impl, the parser didn't recognise it as an impl ."

let whenM cond m = if cond then m () else Result.ok ()

type language =
  | Cabs | Ail | Core | Types

type pp_flag =
  | Annot
  | Loc

type configuration = {
  debug_level: int;
  pprints: language list;
  astprints: language list;
  ppflags: pp_flag list;
  ppouts: (language * string) list;
  typecheck_core: bool;
  rewrite_core: bool;
  sequentialise_core: bool;
  cpp_cmd: string;
  cpp_stderr: bool; (* pipe cpp stderr to stderr *)
  cpp_save: string option;
}

type io_helpers = {
  pass_message: string -> (unit, Errors.error) Result.t;
  set_progress: string -> (unit, Errors.error) Result.t;
  run_pp: string option -> PPrint.document -> (unit, Errors.error) Result.t;
  print_endline: string -> (unit, Errors.error) Result.t;
  print_debug: int -> (unit -> string) -> (unit, Errors.error) Result.t;
  warn: ?always:bool -> (unit -> string) -> (unit, Errors.error) Result.t;
}

let (default_io_helpers, get_progress) =
  let progress = ref 0 in
  { pass_message = begin
      let ref = ref 0 in
      fun str ->
        Cerb_debug.print_success (Printf.sprintf "[%0.4f] %d. %s" (Sys.time ()) !ref str);
        incr ref;
        Result.ok ()
    end
  ; set_progress= (fun _ -> incr progress; Result.ok ())
  ; run_pp= (fun fout_opt doc -> run_pp fout_opt doc; Result.ok ())
  ; print_endline= (fun str -> print_endline str; Result.ok ())
  ; print_debug= (fun n mk_str -> Cerb_debug.print_debug n [] mk_str; Result.ok ())
  ; warn= (fun ?(always=false) mk_str -> warn ~always [] mk_str; Result.ok ())
  }, fun () -> !progress

let cpp (conf, io) ~filename =
  let* () = io.print_debug 5 (fun () -> "C prepocessor") in
  Unix.handle_unix_error begin fun () ->
    let (out_read, out_write) = Unix.pipe () in
    Unix.set_close_on_exec out_read;
    let out_ic = Unix.in_channel_of_descr out_read in
    let (err_ic_opt, err_write) =
      if conf.cpp_stderr then (None, Unix.stderr) else begin
        let (err_read, err_write) = Unix.pipe () in
        Unix.set_close_on_exec err_read;
        let err_ic = Unix.in_channel_of_descr err_read in
        (Some err_ic, err_write)
      end
    in
    let cpp_cmd = Str.split (Str.regexp "[ \t]+") conf.cpp_cmd in
    let cpp_args = Array.of_list @@ cpp_cmd @ [filename] in
    let cpp_pid = Unix.create_process (List.hd cpp_cmd) cpp_args
        Unix.stdin out_write err_write
    in
    Unix.close out_write;
    if not conf.cpp_stderr then Unix.close err_write;
    let rec read acc ic =
      try read (input_line ic :: acc) ic
      with End_of_file -> List.rev acc
    in
    flush_all ();
    let out = read [] out_ic in
    close_in out_ic;
    let err = match err_ic_opt with
    | Some err_ic ->
      let err = read [] err_ic in
      close_in err_ic;
      err
    | None -> [] in
    match Unix.waitpid [] cpp_pid with
    | _, WEXITED n
    | _, WSIGNALED n
    | _, WSTOPPED n ->
      if n <> 0 then
        Result.error (Cerb_location.unknown, Errors.CPP (String.concat "\n" err))
      else
        let txt = String.concat "\n" out in
        (match conf.cpp_save with
        | None -> ()
        | Some cpp_file ->
          try
            let out = open_out cpp_file in
            Printf.fprintf out "%s" txt;
            close_out out
          with _ -> ()
        );
        Result.ok txt
  end ()

let c_frontend ?(cn_init_scope=Cn_desugaring.empty_init)
  conf (pipeline_conf, io) (core_stdlib, core_impl) ~filename
=
  let module C_parser_driver = C_parser_driver.Make(
    struct
      let allow_extra_semicolon = conf.Config.allow_extra_semicolon
      let warn_dropped_gnu_attributes = conf.Config.warn_dropped_gnu_attributes
      let cerb_conf = conf
    end
  ) in
  Cerb_fresh.set_digest filename;
  let parse filename file_content =
    let* cabs_tunit = C_parser_driver.parse_from_string ~filename file_content in
    let* () = io.set_progress "CPARS" in
    let* () = io.pass_message "C parsing completed!" in
    let* () = whenM (List.mem Cabs pipeline_conf.astprints) begin
      fun () -> io.run_pp None (Pp_cabs.pp_translation_unit true true cabs_tunit)
    end in
    let* () = whenM (List.mem Cabs pipeline_conf.pprints) begin
      fun () -> io.warn (fun () -> "TODO: Cabs pprint to yet supported")
    end in
    Result.ok cabs_tunit in
  (* -- *)
  let mk_pp_program pp fout_opt file =
    let fout_opt = List.assoc_opt Ail pipeline_conf.ppouts in
    let saved = !Cerb_colour.do_colour in
    Cerb_colour.do_colour := Unix.isatty Unix.stdout && Option.is_none fout_opt;
    let ret = pp file in
    Cerb_colour.do_colour := saved;
    ret in
  let desugar cabs_tunit =
    let (ailnames, core_stdlib_fun_map) = core_stdlib in
    let impl = Ocaml_implementation.get () in
    let* markers_env, (enum_types, ail_prog) =
      Cabs_to_ail.desugar conf impl (ailnames, core_stdlib_fun_map, core_impl)
        cn_init_scope "main" cabs_tunit in
    (* NOTE: the transition away from the OCaml reference for the implementation is still
     * in progress: while the pipeline statges post-desugaring take it as a parameter (for
     * now read back with [Ocaml_implementation.get]), the memory models still read the
     * reference.
     *
     * The following add to the implementation in the reference the enumerated types
     * registered during the desugaring of the current translation unit. *)
    Ocaml_implementation.insert_enum_types enum_types;
    let* () = io.set_progress "DESUG" in
    let* () = io.pass_message "Cabs -> Ail completed!" in
    let* () =
    (* NOTE: if the debug level is lower the do the printing after the typing *)
      whenM (pipeline_conf.debug_level > 4 && List.mem Ail pipeline_conf.astprints)
        (fun () -> io.run_pp None (Pp_ail_ast.pp_program true false ail_prog)) in
    let* () = whenM (pipeline_conf.debug_level > 4 && List.mem Ail pipeline_conf.pprints)
      begin
        fun () ->
        let fout_opt = List.assoc_opt Ail pipeline_conf.ppouts in
        io.run_pp fout_opt
          (mk_pp_program (Pp_ail.pp_program ~show_include:false) fout_opt ail_prog)
      end in
    Result.ok (markers_env, ail_prog) in
  (* -- *)
  let ail_typechecking ail_prog =
    let* ailtau_prog, _ =
    ErrorMonad.to_exception (fun (loc, err) -> (loc, Errors.AIL_TYPING err))
      conf (Ocaml_implementation.get ())
      (GenTyping.annotate_program ail_prog) in
    let* () = io.pass_message "Ail typing completed!" in
    let* () = whenM (pipeline_conf.debug_level <= 4 && List.mem Ail pipeline_conf.astprints) begin
      fun () ->
        let doc = if pipeline_conf.debug_level = 4 then
          (* (for debug 4) pretty-printing Ail with type annotations *)
          Pp_ail_ast.pp_program_with_annot ailtau_prog
        else
          Pp_ail_ast.pp_program true false ailtau_prog in
        io.run_pp None doc
    end in
    let* () = whenM (pipeline_conf.debug_level <= 4 && List.mem Ail pipeline_conf.pprints) begin
      fun () ->
        let fout_opt = List.assoc_opt Ail pipeline_conf.ppouts in
        let doc = if pipeline_conf.debug_level = 4 then
          (* (for debug 4) pretty-printing Ail with type annotations *)
          mk_pp_program Pp_ail.pp_program_with_annot fout_opt ailtau_prog
        else
          mk_pp_program (Pp_ail.pp_program ~show_include:false) fout_opt ailtau_prog in
        io.run_pp fout_opt doc
    end in
    Result.ok ailtau_prog in
  (* -- *)
  let* () = io.print_debug 2 (fun () -> "Using the C frontend") in
  let* file_content = cpp (pipeline_conf, io) ~filename in
  let* cabs_tunit = parse filename file_content in
  let* markers_env, ail_prog = desugar cabs_tunit in
  let* ailtau_prog = ail_typechecking ail_prog in
  Result.ok (cabs_tunit, (markers_env, ailtau_prog))

let c_frontend_and_elaboration
  ?(cn_init_scope=Cn_desugaring.empty_init) conf (pipeline_conf, io)
  (core_stdlib, core_impl) ~filename
=
  let* cabs_tunit, (markers_env, ailtau_prog) =
    c_frontend ~cn_init_scope conf (pipeline_conf, io)
      (core_stdlib, core_impl) ~filename in
  let core_file =
    Translation.translate core_stdlib conf (Ocaml_implementation.get ())
      core_impl ailtau_prog in
  let* () = io.set_progress "ELABO" in
  let* () = io.pass_message "Translation to Core completed!" in
  Result.ok (Some cabs_tunit, Some (markers_env, ailtau_prog), core_file)

let core_frontend (conf, io) (core_stdlib, core_impl) ~filename =
  Cerb_fresh.set_digest filename;
  let* () = io.print_debug 2 (fun () -> "Using the Core frontend") in
  Core_parser_driver.parse core_stdlib filename >>= function
    | Core_parser_util.Rfile (sym_main, globs, funs, tagDefs) ->
        Result.ok {
           Core.main=   Some sym_main;
           Core.callconv= Config.Normal_callconv; (* TODO *)
           Core.tagDefs= tagDefs;
           Core.stdlib= snd core_stdlib;
           Core.impl=   core_impl;
           Core.globs=  List.map (fun (s, bTy, e) -> (s, Core.GlobalDef (bTy, e))) globs;
           Core.funs=   funs;
           Core.extern=  Pmap.empty compare;
           Core.funinfo= Pmap.empty compare; (* TODO: need to parse funinfo! *)
           Core.loop_attributes0= Pmap.empty compare;
           Core.visible_objects_env= Pmap.empty compare;
        }
    | Core_parser_util.Rstd _ ->
        fatal "Found no main function in the Core program"
    | Core_parser_util.Rimpl _ ->
        failwith "core_frontend found a Rimpl"


let core_rewrite (conf, io) core_file =
  let* () = whenM (conf.debug_level >= 6 && List.mem Core conf.astprints) begin
    fun () ->
      let* () = io.print_endline "BEGIN (before Core rewrite)" in
      let* () = io.run_pp None (Ast_core.ast_file core_file) in
      io.print_endline "END"
  end in
  let* () = whenM (conf.debug_level >= 5 && List.mem Core conf.pprints) begin
    fun () ->
      let* () = io.print_endline "BEGIN (before Core rewrite)" in
      let* () = io.run_pp None (Pp_core.Basic.pp_file core_file) in
      io.print_endline "END"
  end in
  Result.ok (Core_rewrite.rewrite_file core_file)


let untype_file (file: 'a Core.typed_file) : 'a Core.file =
  let open Core in
  let rec untype_pattern (Pattern (annots, pat_)) =
    Pattern ( annots
            , match pat_ with
              | (CaseBase _ as pat_) -> pat_
              | CaseDtor (dtor, pats) ->
                  CaseDtor (dtor, List.map untype_pattern pats) ) in
  let rec untype_pexpr (Pexpr (annots, _, pexpr_) : Core.typed_pexpr) : Core.pexpr =
    let aux = function
    | (PEsym _ as pe) | (PEimpl _ as pe) | (PEval _ as pe) | (PEundef _ as pe) ->
        pe
    | PEerror (str, pe) ->
        PEerror (str, untype_pexpr pe)
    | PEctor (ctor, pes) ->
        PEctor (ctor, List.map untype_pexpr pes)
    | PEcase (pe, pat_pes) ->
        PEcase
          ( untype_pexpr pe
          , List.map (fun (pat, pe) -> (untype_pattern pat, untype_pexpr pe)) pat_pes )
    | PEarray_shift (pe1, ty, pe2) ->
        PEarray_shift (untype_pexpr pe1, ty, untype_pexpr pe2)
    | PEmember_shift (pe1, tag_sym, membr_ident) ->
        PEmember_shift (untype_pexpr pe1, tag_sym, membr_ident)
    | PEmemop (mop, pes) ->
        PEmemop (mop, List.map untype_pexpr pes)
    | PEnot pe ->
        PEnot (untype_pexpr pe)
    | PEop (binop, pe1, pe2) ->
        PEop (binop, untype_pexpr pe1, untype_pexpr pe2)
    | PEconv_int (ity, pe) ->
        PEconv_int (ity, untype_pexpr pe)
    | PEwrapI (ity, iop, pe1, pe2) ->
        PEwrapI (ity, iop, untype_pexpr pe1, untype_pexpr pe2)
    | PEcatch_exceptional_condition (ity, iop, pe1, pe2) ->
        PEcatch_exceptional_condition (ity, iop, untype_pexpr pe1, untype_pexpr pe2)
    | PEstruct (tag_sym, xs) ->
        PEstruct (tag_sym, List.map (fun (z, pe) -> (z, untype_pexpr pe)) xs)
    | PEunion (tag_sym, membr_ident, pe) ->
        PEunion (tag_sym, membr_ident, untype_pexpr pe)
    | PEcfunction pe ->
        PEcfunction (untype_pexpr pe)
    | PEmemberof (tag_sym, membr_ident, pe) ->
        PEmemberof (tag_sym, membr_ident, untype_pexpr pe)
    | PEcall (nm, pes) ->
        PEcall (nm, List.map untype_pexpr pes)
    | PElet (pat, pe1, pe2) ->
        PElet (untype_pattern pat, untype_pexpr pe1, untype_pexpr pe2)
    | PEif (pe1, pe2, pe3) ->
        PEif (untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3)
    | PEis_scalar pe ->
        PEis_scalar (untype_pexpr pe)
    | PEis_integer pe ->
        PEis_integer (untype_pexpr pe)
    | PEis_signed pe ->
        PEis_signed (untype_pexpr pe)
    | PEis_unsigned pe ->
        PEis_unsigned (untype_pexpr pe)
    | PEbmc_assume pe ->
        PEbmc_assume (untype_pexpr pe)
    | PEare_compatible (pe1, pe2) ->
        PEare_compatible (untype_pexpr pe1, untype_pexpr pe2)
    in Pexpr (annots, (), aux pexpr_) in
  let untype_action (Action (loc, a, act_)) =
    Action
      ( loc, a
      , match act_ with
        | Create (pe1, pe2, pref) ->
            Create (untype_pexpr pe1, untype_pexpr pe2, pref)
        | CreateReadOnly (pe1, pe2, pe3, pref) ->
            CreateReadOnly (untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, pref)
        | Alloc (pe1, pe2, pref) ->
            Alloc (untype_pexpr pe1, untype_pexpr pe2, pref)
        | Kill (kind, pe) ->
            Kill (kind, untype_pexpr pe)
        | Store (b, pe1, pe2, pe3, mo) ->
            Store (b, untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, mo)
        | Load (pe1, pe2, mo) ->
            Load (untype_pexpr pe1, untype_pexpr pe2, mo)
        | SeqRMW (b, pe1, pe2, sym, pe3) ->
            SeqRMW (b, untype_pexpr pe1, untype_pexpr pe2, sym, untype_pexpr pe3)
        | RMW (pe1, pe2, pe3, pe4, mo1, mo2) ->
            RMW (untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, untype_pexpr pe4, mo1, mo2)
        | Fence mo ->
            Fence mo
        | CompareExchangeStrong (pe1, pe2, pe3, pe4, mo1, mo2) ->
            CompareExchangeStrong (untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, untype_pexpr pe4, mo1, mo2)
        | CompareExchangeWeak (pe1, pe2, pe3, pe4, mo1, mo2) ->
            CompareExchangeWeak (untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, untype_pexpr pe4, mo1, mo2)
        | LinuxFence mo ->
            LinuxFence mo
        | LinuxLoad (pe1, pe2, mo) ->
            LinuxLoad (untype_pexpr pe1, untype_pexpr pe2, mo)
        | LinuxStore ( pe1, pe2, pe3, mo) ->
            LinuxStore ( untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, mo)
        | LinuxRMW (pe1, pe2, pe3, mo) ->
            LinuxRMW (untype_pexpr pe1, untype_pexpr pe2, untype_pexpr pe3, mo) ) in
  let rec untype_expr (Expr (annots, expr_)) =
    let aux = function
    | Epure pe ->
        Epure (untype_pexpr pe)
    | Ememop (memop, pes) ->
        Ememop (memop, List.map untype_pexpr pes)
    | Eaction (Paction (p, act)) ->
        Eaction (Paction (p, untype_action act))
    | Ecase (pe, xs) ->
        Ecase (untype_pexpr pe, List.map (fun (pat, e) -> (untype_pattern pat, untype_expr e)) xs)
    | Elet (pat, pe1, e2) ->
        Elet (untype_pattern pat, untype_pexpr pe1, untype_expr e2)
    | Eif (pe, e1, e2) ->
        Eif (untype_pexpr pe, untype_expr e1, untype_expr e2)
    | Eccall (a, pe1, pe2, pes) ->
        Eccall (a, untype_pexpr pe1, untype_pexpr pe2, List.map untype_pexpr pes)
    | Eproc (a, nm, pes) ->
        Eproc (a, nm, List.map untype_pexpr pes)
    | Eunseq es ->
        Eunseq (List.map untype_expr es)
    | Ewseq (pat, e1, e2) ->
        Ewseq (untype_pattern pat, untype_expr e1, untype_expr e2)
    | Esseq (pat, e1, e2) ->
        Esseq (untype_pattern pat, untype_expr e1, untype_expr e2)
    | Ebound e ->
        Ebound (untype_expr e)
    | End es ->
        End (List.map untype_expr es)
    | Esave (sym_bTy, xs, e) ->
        Esave (sym_bTy, List.map (fun (sym, (bTy, pe)) -> (sym, (bTy, untype_pexpr pe))) xs, untype_expr e)
    | Erun (a, sym, pes) ->
        Erun (a, sym, List.map untype_pexpr pes)
    | Epar es ->
        Epar (List.map untype_expr es)
    | Ewait tid ->
        Ewait tid
    | Eannot _ | Eexcluded _ ->
        assert false (* only exists during Core runtime *)
    in Expr (annots, aux expr_) in
  let untype_generic_fun_map_decl = function
    | Fun (bty, xs, pe) ->
        Fun (bty, xs, untype_pexpr pe)
    | Proc (loc, mrk, bTy, xs, e) ->
        Proc (loc, mrk, bTy, xs, untype_expr e)
    | ProcDecl _ as decl ->
        decl
    | BuiltinDecl _ as decl ->
        decl in
  let untype_generic_impl_decl = function
    | Def (bTy, pe) ->
        Def (bTy, untype_pexpr pe)
    | IFun (bTy, xs, pe) ->
        IFun (bTy, xs, untype_pexpr pe) in
  let untype_generic_globs = function
    | GlobalDef (bTy, e) ->
        GlobalDef (bTy, untype_expr e)
    | GlobalDecl _ as glob ->
        glob in
  { main= file.main
  ; callconv= file.callconv
  ; tagDefs= file.tagDefs
  ; stdlib= Pmap.map untype_generic_fun_map_decl file.stdlib
  ; impl= Pmap.map untype_generic_impl_decl file.impl
  ; globs= List.map (fun (sym, z) -> (sym, untype_generic_globs z)) file.globs
  ; funs= Pmap.map untype_generic_fun_map_decl  file.funs
  ; extern= file.extern
  ; funinfo= file.funinfo
  ; loop_attributes0= file.loop_attributes0
  ; visible_objects_env= file.visible_objects_env
 }

let typed_core_passes (conf, io) core_file =
  let* () = whenM conf.typecheck_core begin
    fun () ->
      let* _ = Core_typing.typecheck_program core_file in
      io.pass_message "Core typechecking completed!"
  end in
  let* core_file' =
    if conf.rewrite_core then core_rewrite (conf, io) core_file
    else Result.ok core_file
  in
  (* NOTE: unlike the earlier call, this is typechecking after the rewriting and
     the indet passes *)
  let* typed_core_file' = Core_typing.typecheck_program core_file' in
  let typed_core_file'' =
    if conf.sequentialise_core then
      Core_sequentialise.sequentialise_file typed_core_file'
    else
      typed_core_file' in
  Result.ok (untype_file typed_core_file'', typed_core_file'')

let print_core (conf, io) ~filename core_file =
  let* () = whenM (List.mem Core conf.astprints) begin
    fun () ->
      io.run_pp None (Pp_core_ast.pp_file core_file)
  end in
  let* () = whenM (List.mem Core conf.pprints) begin
      fun () ->
      let fout_opt = List.assoc_opt Core conf.ppouts in
      let pp_file file =
        let saved = !Cerb_colour.do_colour in
        Cerb_colour.do_colour := Unix.isatty Unix.stdout && Option.is_none fout_opt;
        let ret = (match List.mem Annot conf.ppflags, List.mem Loc conf.ppflags with
                   | false, false -> Pp_core.Basic.pp_file
                   | false, true -> Pp_core.WithLocations.pp_file
                   | true, false -> Pp_core.WithStd.pp_file
                   | true, true -> Pp_core.WithLocationsAndStd.pp_file
                  ) file in
        Cerb_colour.do_colour := saved;
        ret in
      io.run_pp fout_opt (pp_file core_file)
  end in
  Result.ok core_file

let core_passes (conf, io) ~filename core_file =
  (* If using the switch making load() returning unspecified value undefined, then
     we remove from the Core the code dealing with them. *)
  (* This is disabled for CHERI because some of the CHERI_intrinsics can
     return an unspecified value *)
  let rm_unspecs = Switches.(has_switch SW_strict_reads && not (is_CHERI ())) in
  let core_file =
    if rm_unspecs then
      Remove_unspecs.rewrite_file core_file
    else
      core_file in
  let core_file =
    if Switches.(has_switch SW_copy_prop) then
      Copy_propagation.transform_file ~unwrap_loaded:rm_unspecs core_file
    else
      core_file in
  if conf.sequentialise_core || conf.typecheck_core then
    let* (core_file, typed_core_file) = typed_core_passes (conf, io) core_file in
    let* _ = print_core (conf, io) ~filename typed_core_file in
    Result.ok core_file
  else if conf.rewrite_core then
    core_rewrite (conf, io) core_file >>= print_core (conf, io) ~filename
  else
    print_core (conf, io) ~filename core_file

let interp_backend ~conf io core_file ~args ~batch ~fs =
  let module D = Driver_ocaml in
  let fs_state = match fs with
  | None -> Sibylfs.fs_initial_state
  | Some fs -> Fs_ocaml.initialise fs
  in
  (* TODO: temporary hack for the command name *)
  match batch with
  | (`Batch | `CharonBatch | `JsonBatch) as mode ->
    let executions = D.batch_drive ~conf core_file ("cmdname" :: args) fs_state in
    Result.ok (Either.Left (mode, executions))
  | `NotBatch ->
    let open Core in
    D.drive ~conf core_file ("cmdname" :: args) fs_state >>= function
      | (Vloaded (LVspecified (OVinteger ival)) :: _) ->
          Result.ok (Either.Right begin
            let n = Impl_mem.integer_of_integer_value ival in
            begin try
              Z.to_int n
            with
            | Z.Overflow ->
                warn [] (fun () -> "Return value overlows (wrapping it down to 255)");
                Z .(to_int (n mod (of_int 256)))
            end
          end)
      | (cval :: _) ->
          let* () = io.warn (fun () -> "HELLO> " ^ String_core.string_of_value cval) in
          Result.ok (Either.Right 0)
      | [] ->
          let* () = io.warn (fun () -> "BACKEND FOUND EMPTY RESULT") in
          Result.ok (Either.Right 0)

(* NOTE: Every map needs to be serialised as associated lists, since marshalling
 * maps would require the flag Marshal.Closures. In this case, the output of
 * marshaling can only be read back in processes that run exactly the same
 * program, with exactly the same compiled code. *)
type 'a core_dump =
  { dump_main: Symbol.sym option;
    dump_callconv: Config.calling_convention;
    dump_tagDefs: (Symbol.sym * (Cerb_location.t * Annot.attributes * Ctype.tag_definition)) list;
    dump_globs: (Symbol.sym * ('a, unit) Core.generic_globs) list;
    dump_funs: (Symbol.sym * (unit, 'a) Core.generic_fun_map_decl) list;
    dump_extern: (Symbol.identifier * (Symbol.sym list * Core.linking_kind)) list;
    dump_funinfo: (Symbol.sym * (Cerb_location.t * Annot.attributes * Ctype.ctype * (Symbol.sym option * Ctype.ctype) list * bool * bool)) list;
    (* dump_loop_attributes: (int * Annot.attributes) list; *)
  }

let sym_compare (Symbol.Symbol (d1, n1, _)) (Symbol.Symbol (d2, n2, _)) =
  if d1 = d2 then compare n1 n2
  else Digest.compare d1 d2

let cabsid_compare (Symbol.Identifier (_, s1)) (Symbol.Identifier (_, s2)) =
  String.compare s1 s2

let map_from_assoc compare =
  List.fold_left (fun acc (k, v) -> Pmap.add k v acc) (Pmap.empty compare)

let version_info =
  Printf.sprintf "ocaml:%s+cerb:%s+mem:%s"
    (Sys.ocaml_version)
    (Version.version)
    (Impl_mem.name)

let read_core_object (conf, io) ?(is_lib=false) (core_stdlib, core_impl) filename =
  let open Core in
  let ic = open_in_bin filename in
  let v = input_line ic in
  if v <> version_info
  then
    warn [] (fun () ->
      "read core_object file produced with a different version of Cerberus => " ^ v
    );
  let dump: 'a core_dump = Marshal.from_channel ic in
  close_in ic;
  let core_file = {
    main=     dump.dump_main;
    callconv= dump.dump_callconv;
    tagDefs=  map_from_assoc sym_compare dump.dump_tagDefs;
    stdlib=   snd core_stdlib;
    impl=     core_impl;
    globs=    dump.dump_globs;
    funs=     map_from_assoc sym_compare dump.dump_funs;
    extern=   map_from_assoc cabsid_compare dump.dump_extern;
    funinfo=  map_from_assoc sym_compare dump.dump_funinfo;
    loop_attributes0= Pmap.empty compare(* map_from_assoc compare dump.dump_loop_attributes *);
    visible_objects_env= Pmap.empty compare
  } in
  if not is_lib then
    print_core (conf, io) ~filename core_file
  else
    Result.ok core_file

let write_core_object core_file fname =
  let open Core in
  let dump: 'a core_dump =
    { dump_main = core_file.main;
      dump_callconv = core_file.callconv;
      dump_tagDefs = Pmap.bindings_list core_file.tagDefs;
      dump_globs = core_file.globs;
      dump_funs = Pmap.bindings_list core_file.funs;
      dump_extern = Pmap.bindings_list core_file.extern;
      dump_funinfo = Pmap.bindings_list core_file.funinfo;
(*      dump_loop_attributes = [] (*Pmap.bindings_list core_file.loop_attributes0*); *)
    }
  in
  let oc = open_out_bin fname in
  output_string oc (version_info ^ "\n");
  Marshal.to_channel oc dump [];
  close_out oc


(* FIXME: this is not working *)
(*
let ocaml_backend (conf, io) ~filename ~ocaml_corestd core_file =
  (* the OCaml backend really needs things to have been sequentialised *)
  (fun (_, typed_core) ->
     if conf.sequentialise_core then typed_core
     else Core_sequentialise.sequentialise_file typed_core)
  <$> typed_core_passes (conf, io) core_file
  >>= Codegen_ocaml.gen filename ocaml_corestd
*)

(* Profiles: used to pick the settings of Config.config that depend on the
 * dialect of C that is selected (see the --std option of the driver).
 * NOTE: a new dialect dependent field of Config.config should be added to
 * [t] (and not to the parameters of mk_config), so that every profile
 * has to say something about it. *)
module Profile = struct
  type t = {
    (* C lexing *)
    lexicon: Config.lexicon;
    (* Parsing *)
    allow_extra_semicolon: bool;
    (* Extensions *)
    gnu_label_as_value: bool; (* GNU extension *)
    (* Desugaring *)
    non_atomic_function_return_types: bool; (* C23 §6.7.7.4#4 *)
    allow_non_constant_offsetof_designator: bool; (* de facto extension *)
    (* Ail typing *)
    allow_void_ptr_arithmetic: bool; (* GNU extension *)
    allow_void_return: bool; (* GNU extension *)
  }

  (* ISO C11: the default profile *)
  let c11 = {
    lexicon= Config.C11;
    allow_extra_semicolon= false;
    gnu_label_as_value= false;
    non_atomic_function_return_types= false;
    allow_non_constant_offsetof_designator= false;
    allow_void_ptr_arithmetic= false;
    allow_void_return= false;
  }

  (* ISO C23 *)
  let c23 = {
    c11 with
    lexicon= Config.C23;
    allow_extra_semicolon= false;
    non_atomic_function_return_types= true;
  }

  let predefined_macros prof =
    match prof.lexicon with
      | Config.GNU11
      | Config.GNU23 ->
          (* GCC and clang define this when __int128 is supported *)
          [ ("__SIZEOF_INT128__", Some "16") ]
      | Config.C11
      | Config.C23 ->
          []

  let with_gnu ~lexicon prof = {
    prof with
    lexicon;
    allow_extra_semicolon= true;
    gnu_label_as_value= true;
    allow_non_constant_offsetof_designator= true;
    allow_void_ptr_arithmetic= true;
    allow_void_return= true;
  }

  (* ISO C11 with the GNU extensions *)
  let gnu11 = with_gnu ~lexicon:Config.GNU11 c11

  (* ISO C23 with the GNU extensions *)
  let gnu23 = with_gnu ~lexicon:Config.GNU23 c23

  (* the names used by the --std option *)
  let names =
    [ "c11", c11; "gnu11", gnu11; "c23", c23; "gnu23", gnu23 ]
end

let mk_config
  ~backend_name
  ~agnostic
  ~gnu_label_as_value
  ~lexicon
  ~asm_keyword
  ~cerb_keywords
  ~cerb_builtins
  ~allow_extra_semicolon
  ~warn_dropped_gnu_attributes
  ~ignore_bitfields
  ~non_atomic_function_return_types
  ~allow_non_constant_offsetof_designator
  ~allow_distinct_ptr_types_comparison
  ~allow_void_ptr_arithmetic
  ~allow_void_return
  ~execution_mode
  ~concurrency
  ~do_stepping
  ~do_tracing
  ~fs_dump
=
  let is_CN = String.equal backend_name "Cn" in
  Config.{
    agnostic;
    gnu_label_as_value;
    lexicon;
    asm_keyword;
    cerb_keywords;
    cerb_builtins;
    magic_comments= Switches.(has_switch SW_at_magic_comments);
    magic_comment_char=
      if Switches.(has_switch SW_magic_comment_char_dollar)
      then '$'
      else '@';
    allow_extra_semicolon;
    warn_dropped_gnu_attributes;
    ignore_bitfields;
    non_atomic_function_return_types;
    allow_non_constant_offsetof_designator;
    allow_distinct_ptr_types_comparison;
    allow_void_ptr_arithmetic;
    allow_void_return;
    calling_convention=
      Config.(if Switches.has_switch SW_inner_arg_temps
        then Inner_arg_callconv else Normal_callconv);
    is_PNVI= Switches.is_PNVI ();
    is_CHERI= Switches.is_CHERI ();
    is_CN;
    with_record_marker= is_CN;
    strict_pointer_arith= Switches.has_strict_pointer_arith ();
    branching_on_unspec= Translation_effect.(
      if Switches.(has_switch SW_branching_on_unspec_is_nd)
      then Elab_ND else Elab_UB
    );
    no_seq_rmw= is_CN || String.equal backend_name "Bmc";
    execution_mode;
    concurrency;
    do_stepping;
    do_tracing;
    fs_dump;
  }

let mk_config_with_profile
  ~backend_name
  ~agnostic
  ~profile
  ~asm_keyword
  ~cerb_keywords
  ~cerb_builtins
  ~warn_dropped_gnu_attributes
  ~ignore_bitfields
  ~allow_distinct_ptr_types_comparison
  ~execution_mode
  ~concurrency
  ~do_stepping
  ~do_tracing
  ~fs_dump
=
  let is_CN = String.equal backend_name "Cn" in
  Config.{
    agnostic;
    lexicon= profile.Profile.lexicon;
    gnu_label_as_value= profile.Profile.gnu_label_as_value;
    asm_keyword;
    cerb_keywords;
    cerb_builtins;
    magic_comments= Switches.(has_switch SW_at_magic_comments);
    magic_comment_char=
      if Switches.(has_switch SW_magic_comment_char_dollar)
      then '$'
      else '@';
    allow_extra_semicolon= profile.Profile.allow_extra_semicolon;
    warn_dropped_gnu_attributes;
    ignore_bitfields;
    non_atomic_function_return_types= profile.Profile.non_atomic_function_return_types;
    allow_non_constant_offsetof_designator= profile.Profile.allow_non_constant_offsetof_designator;
    allow_distinct_ptr_types_comparison;
    allow_void_ptr_arithmetic= profile.Profile.allow_void_ptr_arithmetic;
    allow_void_return= profile.Profile.allow_void_return;
    calling_convention=
      Config.(if Switches.has_switch SW_inner_arg_temps
        then Inner_arg_callconv else Normal_callconv);
    is_PNVI= Switches.is_PNVI ();
    is_CHERI= Switches.is_CHERI ();
    is_CN;
    with_record_marker= is_CN;
    strict_pointer_arith= Switches.has_strict_pointer_arith ();
    branching_on_unspec= Translation_effect.(
      if Switches.(has_switch SW_branching_on_unspec_is_nd)
      then Elab_ND else Elab_UB
    );
    no_seq_rmw= is_CN || String.equal backend_name "Bmc";
    execution_mode;
    concurrency;
    do_stepping;
    do_tracing;
    fs_dump;
  }
