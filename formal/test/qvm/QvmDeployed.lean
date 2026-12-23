import Midfall.Gen.ToCst
import Midfall.Ir.Blocks.Quotient.Block
import Midfall.Proofs.Coverage.Blocks.Quotient.NativeCheck
import DeployedProgram

/-!
# QvmDeployed: the deployed quotient program and native bodies, run through the check

## Purpose
An end-to-end run (`lake exe midfall-qvm-deployed <key .sol> <verifier .sol>`): the quotient
program stored in a deployed verifying-key contract is decoded into `QInstr`, the bodies of the
native arms are read from the verifier's text and annotated (`NativeBody.lean`), and what the
interpreter's theorems assume of the two is evaluated: `Qvm.wf` on the program, `natAccB` on the
bodies. The meaning of each body is run too, at one store. Then the check itself runs on the whole
interpreter block. Compiled code, not a proof: it reports what the functions return. Nothing of the
deployed files is stored here.

## Main definitions
* `payloadOf`: the key's payload, from the contract's `mstore(add(payload, …), …)` lines.
* `decodeOne`, `decodeAll`: the program's decoder.
* `mkCfg`: the configuration of the deployed memory map ("V l.n" is line `n` of the verifier).
* `meaningRun`: the meaning of a body, run at one store.
* `run`: the comparisons, the verdicts and the times.

## Main statements
None: this file only computes. `natAcc_of_check` says what the verdict on the bodies means.

## Proof strategy
None. The decoder and the annotator are not trusted: `run` encodes the decoded program again and
compares the bytes, and erases the annotated bodies and compares the syntax trees.

## Assumptions
The start state binds `vk` and `r` and knows no value; its meaningful slots are those of the main
block's entry (`startState`). The code between the first registers and the loop (V
l.1440–1564: the bucket and power loops, the identities computed inline) is not in the block. The
code hash is a placeholder.

## References
SPEC §7.1, §18.10, §18.11; `test/qvm/README.md`.
-/
set_option autoImplicit false

open Midfall.Ir Midfall.Ir.Qvm Midfall.QvmTest Midfall.Proofs.Coverage.Qvm
open YulSemantics.EVM (U256)

/-! ### The run -/

/-- **The start state**: every slot is meaningful but those that touch the bytes from `0x80` to the
    payload's end (the memory below the generated layout, and the payload, which the key load
    writes). -/
def startState : SState :=
  ⟨["vk", "r"], [], (DSet.all.kill 0x80 vkMptr).kill vkMptr challengeMptr, true, []⟩

/-- `QPre` on the start state, decided. -/
def qpre (cfg : QCfg) (p : List QInstr) : Bool :=
  let L := qLayout cfg p
  (regs ++ armNames).all (· ∉ startState.ns) && "r" ∈ startState.ns && "vk" ∈ startState.ns &&
  (List.range cfg.ndata).all (startState.D.has L .data) &&
  (List.range (cfg.npow - 1)).all (fun i => startState.D.has L .spow (i + 1)) &&
  (List.range cfg.nsel).all (startState.D.has L .sel)

/-- The verdict of the check on code, from a start state. -/
def verdict (C : Ctx) (S : SState) (b : List ACode) : String :=
  match checkL C none S 0 b with
  | .ok R => s!"accepted, normal exit {R.nx.isSome}, leave exit {R.lv.isSome}"
  | .error e => s!"REJECTED: {(repr e).pretty.take 400}"

/-- The instructions `wfStep` rejects: index, byte offset, spilled depth, live top. -/
def wfFailures (cfg : QCfg) (p : List QInstr) : List (Nat × QInstr × QAbs) :=
  let len := (encodeProg p).length
  let go := p.foldl (init := (0, QAbs.init, [])) fun (j, a, bad) i =>
    (j + 1, stepAbs a i, if wfStep cfg len a i then bad else (j, i, a) :: bad)
  go.2.2.reverse

/-- Runs `f` five times; its result and the least time in milliseconds. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let once := do
    let t0 ← IO.monoNanosNow
    let x ← IO.lazyPure f
    return (x, ((← IO.monoNanosNow) - t0) / 1000000)
  let mut best ← once
  for _ in List.range 4 do
    let r ← once
    if r.2 < best.2 then best := r
  return best

/-- Prints a comparison between the model's value and the deployed literal. -/
def cmp (what : String) (model deployed : Nat) : IO Unit :=
  IO.println s!"  {what}: model {model}, deployed {deployed}: \
    {if model = deployed then "equal" else "DIFFERENT"}"

/-- How many instructions satisfy `f`. -/
def count (p : List QInstr) (f : QInstr → Bool) : Nat := (p.filter f).length

/-- **The meaning of a native body, run** from the register file its hypothesis `NatSem` fixes
    (every register of the bound `T`, `y` and `r`), at a made-up store, with `q_pc` at two places.
    `NatSem` asks that the body ends normally and changes no register, and that what it writes
    does not depend on `q_pc`: the Boolean says whether both hold, the text also says which slots it
    changed. One store is not a proof. -/
def meaningRun (cfg : QCfg) (p : List QInstr) (n : NK) (code : List ACode) : Bool × String :=
  let L := qLayout cfg p
  let σ : Store := fun
    | .mem r i =>
      BitVec.ofNat 256 ((7919 * (i + 1) + 104729 * ((toString r).length + 1)) ^ 12 % frMod)
    | _ => 0
  let at' := fun off =>
    let T := NB (qLayout cfg p) cfg p startState n off
    let V := T.ns.map fun x =>
      (x, (look T.K x).getD (if x = "r" then BitVec.ofNat 256 frMod else 5))
    match semL (qC (qLayout cfg p) []) {} (Oracle.ordinary fun _ _ => none) code V σ with
    | .next V' σ' => some (decide (V' = V), σ')
    | _ => none
  match at' 1, at' 1000 with
  | some (k, τ), some (k', τ') =>
      let slots := ([.vk, .data, .sel, .numer, .spow, .stack] : List RegionName).flatMap fun r =>
        (List.range (L.region r).words).map (Slot.mem r)
      let changed := slots.filter fun s => τ s ≠ σ s
      let named := changed.filterMap fun | .mem r i => if r = .stack then none else some (r, i)
                                          | _ => none
      let same := slots.all fun s => τ s = τ' s
      (k && k' && same, s!"ends normally; registers kept {k && k'}; same store at both places \
        {same}; changed: {named} and {changed.length - named.length} \
        stack words")
  | _, _ => (false, "does NOT end normally")

/-- **The native bodies**: read from the verifier's text and annotated in the bound `NB`. Reports,
    for each: the comparison of its erasure with the parsed text, its call sites, where the check's
    end state leaves the bound, and its meaning. `none` when one is not read or its meaning is not
    as `NatSem` asks. -/
def natives (src : String) (cfg : QCfg) (p : List QInstr) : IO (Option (NK → List PCode)) := do
  let L := qLayout cfg p
  let mut out : List (NK × List PCode) := []
  match nativeBodies src with
  | .error e => IO.println s!"native bodies not read: {e}"; return none
  | .ok bodies =>
    for (n, b) in bodies do
      let T := NB (qLayout cfg p) cfg p startState n 0
      -- `q_pc` is left out: no body may depend on where its instruction stands.
      let S : Env := ⟨T.ns, T.K.filter fun (q : String × U256) => q.1 ≠ "q_pc"⟩
      match annL L S b with
      | .error e => IO.println s!"  {repr n}: not annotated: {e}"; return none
      | .ok (c, _) =>
        let code := toACodeL c
        let same := YulSemantics.SyntaxEq.stmtsBeq (emitL code) b
        let r := match checkL (qC (qLayout cfg p) []) none T 0 code with
          | .error e => s!"REJECTED: {(repr e).pretty.take 400}"
          | .ok ⟨some S, none⟩ =>
              let names := decide (S.ns = T.ns)
              let vals := (T.K.map Prod.fst).filter fun x => look S.K x ≠ look T.K x
              let slots := ([.vk, .data, .sel, .numer, .spow] : List RegionName).map fun r =>
                (r, ((List.range (L.region r).words).filter fun i =>
                  T.D.has L r i && !S.D.has L r i).length)
              s!"accepted; scope kept {names}; values lost {vals}; slots lost {slots}; \
                stack words written {((List.range cfg.nstack).filter (S.D.has L .stack)).length}; \
                bound kept {keepsB cfg p T S}"
          | .ok _ => "an exit that is not the normal one"
        IO.println s!"  {repr n}: erasure equals the text {same}; sites {sitesL code 0}; {r}"
        let (fine, m) := meaningRun cfg p n code
        IO.println s!"    meaning: {m}"
        unless fine do return none
        out := (n, c) :: out
  return some fun n => (out.lookup n).getD []

/-- Reads the two contracts, decodes, compares, then evaluates and times the hypotheses and the
    check. -/
def run (key verifier : String) : IO UInt32 := do
  let pay ← match payloadOf key payloadLen with
    | .ok b => pure b
    | .error e => IO.eprintln e; return 1
  let bytes := pay.extract (progMptr - vkMptr) (progMptr - vkMptr + progLen)
  let p ← match decodeAll bytes progLen 0 with
    | .ok p => pure p
    | .error e => IO.eprintln e; return 1
  let cfg := mkCfg pay
  let len := (encodeProg p).length
  IO.println s!"payload {pay.size} bytes; program {bytes.size} bytes, {p.length} instructions"
  let ms := p.filterMap fun | .modarith7 m => some m | _ => none
  IO.println s!"  modarith7 {ms.length} (blocks: lin {(ms.map (·.lin.length)).sum}, \
    row {(ms.map (·.rows.length)).sum}, pair {(ms.map (·.pairs.length)).sum}, \
    mem {(ms.map (·.mems.length)).sum}, prod {(ms.map (·.prods.length)).sum}), \
    fold_selector {count p fun | .foldSelector .. => true | _ => false}, \
    native {(p.filterMap fun | .native n => some n | _ => none).map repr}"
  IO.println s!"re-encoding equals the program's bytes: {encodeProg p == bytes.toList}"
  IO.println s!"the model's payload equals the key's: {cfg.romBytes p == pay.toList}"
  IO.println "addresses:"
  cmp "q_const_mptr" cfg.constAddr constMptr
  cmp "q_program_mptr" cfg.progAddr progMptr
  cmp "end of payload" (cfg.dataAddr len) challengeMptr
  cmp "y" (cfg.dataAddr len + 32 * cfg.yIdx) yMptr
  cmp "selector buckets" (cfg.selAddr len) selMptr
  cmp "accumulator" (cfg.numerAddr len) numerMptr
  cmp "powers" (cfg.spowAddr len) spowMptr
  cmp "stack" (cfg.stackAddr len) stackMptr
  cmp "end of stack" (cfg.endAddr len) stackEnd
  let (w, tw) ← timed fun _ => Qvm.wf cfg p
  IO.println s!"(a) Qvm.wf: {w} ({tw} ms); configuration ok: {cfg.ok len}; QPre: {qpre cfg p}"
  for (j, i, a) in wfFailures cfg p do
    IO.println s!"  wfStep rejects instruction {j} at {repr a}: {repr i}"
  IO.println "(b) native bodies, from the bound NB:"
  let some nb ← natives verifier cfg p | return 1
  let (h, th) ← timed fun _ => natAccB (qLayout cfg p) cfg p startState [] nb
  IO.println s!"    natAccB (every native instruction of the program): {h} ({th} ms)"
  let C := qC (qLayout cfg p) []
  let (v, tc) ← timed fun _ => verdict C startState (qBlock cfg p 77 nb)
  IO.println s!"(c) checkL on the block, deployed native bodies: {v} ({tc} ms)"
  let (v, tc) ← timed fun _ => verdict C startState (qBlock cfg p 77 fun _ => [])
  IO.println s!"    checkL on the block, native bodies empty: {v} ({tc} ms)"
  -- The control: one changed program byte (the middle one) must make the check reject.
  let k := progMptr - vkMptr + progLen / 2
  let L := { qLayout cfg p with rom := some ⟨.vk, "vk", pay.set! k (pay.getD k 0 ^^^ 1)⟩ }
  let v2 := verdict ⟨L, []⟩ startState (qBlock cfg p 77 nb)
  IO.println s!"(d) control, program byte {progLen / 2} changed: {v2}"
  let good := w && qpre cfg p && h && v.startsWith "accepted" && v2.startsWith "REJECTED"
  IO.println (if good then "OK" else "FAIL")
  return if good then 0 else 1

/-- See the module docstring. -/
def main : List String → IO UInt32
  | [key, verifier] => do run (← IO.FS.readFile key) (← IO.FS.readFile verifier)
  | _ => do
      IO.eprintln "usage: lake exe midfall-qvm-deployed <key contract .sol> <verifier .sol>"
      return 2
