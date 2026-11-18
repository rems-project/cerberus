open Nondeterminism
open Memory_model
open Config

let runND exec_mode (m: ('a, Driver.step_kind, 'err, 'st) ndM) (st0: 'st)
  : (('a, 'err, 'st) nd_status * 'st) list
=
  let rec aux (ND m_act) st =
    match m_act st with
    | (NDactive a, st') ->
        [(Active a, st')]
    | (NDkilled r, st') ->
        [(Killed (st', r), st')]
    | (NDnd (info, str_ms), st') ->
        let ret = begin match exec_mode with
          | Random ->
              let i = Random.int (List.length str_ms) in
              let (_, m) = List.nth str_ms i in
              aux m st'
          | Exhaustive ->
              List.fold_left (fun acc (idx, (info, m_act)) ->
                aux m_act st' @ acc
              ) [] (List.mapi (fun n z -> (n, z)) str_ms)
        end in ret
    | (NDstep (_, [(_, m_act')]), st') ->
        (* A step with a single alternative (the driver wraps every step it
            performs in such an NDstep, for the web UI): continue directly
            with a tail call, so that long deterministic executions neither
            grow the stack nor pay the cost of a choice at every step. *)
        aux m_act' st'
    | (NDstep (info, str_ms), st') ->
        aux (ND (fun st -> NDnd (info, str_ms), st)) st'
  in aux m st0
