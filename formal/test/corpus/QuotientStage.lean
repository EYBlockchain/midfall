import Corpus
import ToyPairing
import Conformance.Bundle
import Midfall.Proofs.Algebra.Stages.Early
import Midfall.Proofs.Algebra.Stages.Linearization
import Midfall.Proofs.Algebra.Stages.QuotientV.Linearize
import Midfall.Proofs.Algebra.Stages.Opening
import Midfall.Proofs.Algebra.Stages.QuotientFamilies
import Midfall.Proofs.Algebra.Stages.QuotientGates
import Midfall.Proofs.Algebra.Stages.Quotient.LookupEval

/-!
# QuotientStage: the typed quotient block against the Reference, the block's code, and a proof

## Purpose
Tests `Midfall/Proofs/Algebra/Stages/Quotient.lean` and the statements about the quotient block; it
was written before they were proved.

    .lake/build/bin/midfall-stages quotient corpus/pin-outputs \
      corpus/conformance/poseidon-testsrs [circuit …]

For each recorded circuit with a plan, on pseudo-random messages of the scheduled kinds, over the
toy group (`ToyPairing`), and on edge cases (`cases`):
* `linearize_ok`: the queries of the Reference's `linearizeAt` satisfy the three equations of
  `QueriesMatch` with the values of `transcriptT`, `lagrangeT`, `quotientT` and `linStage`;
* `linearize_err`: where `linearizeAt` fails, it fails at the lookup inversion;
* `linearize_panics_iff`: `linearizeAt` fails exactly when some lookup input has the denominator 0
  (`SomeDenominatorZero`, computed);
* W5, `linearization_refines`: the meaning of the linearization block, on a store with `x` at
  `X_MPTR` and junk elsewhere, writes `linStage` at `QUOTIENT_MPTR` and nothing else, for the plan's
  `k` and for `k = 0` (`linChecks`);
* W4: the meaning (`semL`) of the planned quotient block, run on a store that holds the inputs and
  junk elsewhere, leaves the values of `quotientT` and changes nothing outside `quotW`;
* parts of the block alone: `inputs_sem`, `trashTerm_adds` (`partChecks`), and once
  `products_run` (`productsOk`);
* the pieces of the block alone (`pieceChecks`): `prologue_sem`, `inline_adds`, `native_adds`,
  `permBody_adds`, `lookups_adds`, `loop_adds`, `trash_adds`, `finish_sem`, each from accumulators
  that are not 0, against `Accs.foldAll`;
* `facts`: the numeric facts about the plan (`QuotFacts`, `PermSizes`, the sizes in `LkRel`), the
  words of the gates (`places_plan`), the counts (`counts_eq`), and the pure statements
  `gate_targets` and `permVals_eq`.
For the recorded proof of the Rust prover: `quotientT` against `trace.json`, which has the values
recorded from the contract.

## Main definitions
* `qPlan`: the final plan, the quotient's part of the main block, and the steps to it.
* `refChecks`, `wordChecks`: the comparisons with the Reference and with the code.
* `linChecks`: the linearization block against `linStage`.
* `pieceChecks`, `facts`: the statements about the pieces and about the planner.
* `bundleChecks`: the comparison with `trace.json`.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Corpus` and `ToyPairing`.

## References
docs/STAGES.md §6, groups W4, V4 and V5;
`corpus/conformance/README.md`.
-/

set_option autoImplicit false

namespace Midfall.Corpus.QuotientStage

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Lowering Midfall.Reference
open Midfall.Conformance Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs (rotPoint)
open Midfall.Proofs.Quotient (Accs Item onMain nativeItems)
open Midfall.Ir
open YulSemantics.EVM (U256)

/-- A named check. -/
abbrev Check := String × Bool

/-! ### Inputs -/

/-- Pseudo-random messages of the given kinds. -/
def randomMsgs (seed : Nat) (K : List WireSlot) : List (Msg (Fr r) Toy) :=
  K.zipIdx.map fun (k, i) =>
    let z : Fr r := frOfDigest (keccak256 (natToBytesBE (seed * 1000000 + i) 32))
    match k with
    | .g1 => .g1 (.ofAdd z)
    | .fr => .fr z

/-- A key over the toy group: a commitment is the hash of its encoding. -/
def toyKey (vk : VerifyingKey (Fr r) Bytes) : VerifyingKey (Fr r) Toy :=
  vk.mapG fun b => .ofAdd (frOfDigest (keccak256 b))

/-- The public inputs of the test. -/
def publicInputs (n : Nat) : Array (Fr r) := (Array.range n).map fun i => (i * i + 7 : Nat)

/-- **The final plan, the quotient's part of the main block, and the steps to it**, as `Plan.build`
    computes them (`exists_quotOf`). -/
def qPlan (I : GenInput) : Except String (Plan × QuotientBlock × QSteps) := do
  let err {A : Type} (x : Except Gen.Quotient.CError A) :=
    x.mapError fun e => s!"no quotient plan, {repr e}"
  let p₀ ← (Plan.of I ⟨0, 0, 0, 0, 0⟩).mapError fun e => s!"no plan, {repr e}"
  let (p, q) ← err (p₀.compiled keccak256)
  let Q ← err q.block
  let cs := p.input.vk.cs
  let deg := p.input.vk.csDegree
  let (P, gs) ← err (Gen.Quotient.quotientProgram cs deg p.qWords)
  let D : QSteps := {
    certHash := q.certHash
    program := q.program
    forms := gs.map (·.1)
    exprs := gs.map (·.2)
    perm := ← err (Gen.Quotient.permPlan cs deg p.qWords)
    lookups := ← err (Gen.Quotient.lookupPlans cs deg p.qWords)
    trash := ← err (Gen.Quotient.trashTerms cs p.qWords)
    inline := ← err (Gen.Quotient.identsOf P gs .inline)
    native := ← err (Gen.Quotient.identsOf P gs .native) }
  return (p, Q, D)

/-! ### Against the Reference -/

/-- The fault as a text. -/
def faultText : Fault → String
  | .panic s => s!"panic {s}"
  | .error _ => "error"

/-- The equations of `QueriesMatch`, by name. -/
def matchChecks (p : Plan) (vk : VerifyingKey (Fr r) Toy) (rd : Reads (Fr r) Toy)
    (q : Quot (Fr r)) (lin : Fr r × Fr r) (qs : Array (VerifierQuery (Fr r) Toy)) : List Check :=
  let P := p.protocol
  [("seen", decide (qs.toList.map Schedule.seen =
      P.queries.map fun s => (s.1, rotPoint vk rd.x s.2))),
   ("evals", decide (qs.toList.map (·.eval) = P.queries.map fun s => evalT p rd q s.1 s.2)),
   ("coms", decide (qs.toList.map (fun v => refValue v.commitment) =
      P.queries.map fun s => some (comT p vk rd q lin s.1)))]

/-! ### Against the code -/

/-- Junk: what a slot holds that no relation speaks about. -/
def junk : Slot → U256
  | .mem r i => BitVec.ofNat 256 ((((toString r).length * 1000003 + i) * 7919 + 104729) ^ 9)
  | _ => 0

/-- **The data region with the block's inputs**, junk in every other word. -/
def dataOf (p : Plan) (rd : Reads (Fr r) Toy) (lg : Lagr (Fr r)) : Array U256 :=
  let m := p.layout
  let ix := dataIx m.challengeMptr
  let start : Array U256 := (Array.range ((m.selectorAccMptr - m.challengeMptr) / 32)).map
    fun i => junk (.mem .data i)
  let words : List (Nat × Fr r) :=
    rd.evals.zipIdx.map (fun v => (ix (p.evalPtr v.2), v.1)) ++
    rd.user.zipIdx.map (fun v => (v.2, v.1)) ++
    [(ix (m.slot .theta), rd.theta), (ix (m.slot .beta), rd.beta), (ix (m.slot .gamma), rd.gamma),
     (ix (m.slot .trash), rd.trash), (ix (m.slot .y), rd.y), (ix (m.slot .x), rd.x),
     (ix (m.slot .l0), lg.l0), (ix (m.slot .lLast), lg.lLast), (ix (m.slot .lBlind), lg.lBlind),
     (ix (m.slot .instanceEval), lg.instEval)]
  words.foldl (fun a w => a.setIfInBounds w.1 (wd w.2)) start

/-- The regions that the block may write, and the data, as arrays: a store with fast reads. -/
abbrev Tables := List (RegionName × Array U256)

/-- The store of the tables, junk elsewhere. -/
def Tables.store (t : Tables) : Store
  | .mem r i => match t.lookup r with
      | some a => a.getD i (junk (.mem r i))
      | none => junk (.mem r i)
  | k => junk k

/-- Read the tables back from a store. -/
def Tables.read (t : Tables) (σ : Store) : Tables :=
  t.map fun e => (e.1, (Array.range e.2.size).map fun i => σ (.mem e.1 i))

/-- Run statements one after the other; the store is copied into tables after each. -/
def runAll (C : Ctx) : List ACode → Vars → Tables → Except String (Vars × Tables)
  | [], V, t => .ok (V, t)
  | c :: cs, V, t => match c.sem C {} (Oracle.ordinary fun _ _ => none) V t.store with
      | .next V' σ =>
          -- slots of no table must keep their junk
          if ([.vk, .tr, .fr, .fmp, .inv, .msm, .ex "stack2"] : List RegionName).all (fun r =>
              (List.range 4).all fun i =>
              σ (.mem r i) = junk (.mem r i)) then runAll C cs V' (t.read σ)
          else .error "a slot of another region changed"
      | .reject => .error "rejects"
      | .returned .. => .error "returns"
      | .leave .. => .error "leaves"

/-- **The block's code computes `quotientT`** on one input: its values, the frame, the variables. -/
def wordChecks (p : Plan) (Q : QuotientBlock) (rd : Reads (Fr r) Toy) (lg : Lagr (Fr r))
    (q : Quot (Fr r)) : List Check :=
  let m := p.layout
  let C : Ctx := { L := { region := fun _ => ⟨0, 0⟩, bounded := by simp },
                   F := Q.helpers.map PFn.sig }
  let input := dataOf p rd lg
  -- each region: three words more than the block may write (`quotW`); an inline gate uses word 0
  -- of the stack also when the plan has no stack
  let nstack := max 1 Q.cfg.nstack
  let blank (r : RegionName) (n : Nat) := (r, (Array.range (n + 3)).map fun i => junk (.mem r i))
  let t₀ : Tables := [(.data, input), blank .sel m.numSimpleSelectors, blank .numer 1,
    blank .spow Q.cfg.npow, blank .stack nstack]
  let V₀ : Vars := [("success", 1), ("r", rW)]
  match (Qvm.quotientBlockPC Q.cfg Q.prog Q.parts).toACode with
  | .block b => match runAll C b V₀ t₀ with
      | .error e => [("the code " ++ e, false)]
      | .ok (V, t) =>
          let e := dataIx m.challengeMptr (m.slot .quotientEval)
          let d := (t.lookup .data).getD #[]
          [("code: quotient eval", d.getD e 0 == wd q.eval),
           ("code: buckets", (((t.lookup .sel).getD #[]).toList.take m.numSimpleSelectors) ==
             q.buckets.map wd),
           ("code: frame", ([(.sel, m.numSimpleSelectors), (.numer, 1),
               (.spow, Q.cfg.npow), (.stack, nstack)] : List (RegionName × Nat)).all fun (r, n) =>
             (List.range 3).all fun i =>
               ((t.lookup r).getD #[])[n + i]? == some (junk (.mem r (n + i)))),
           ("code: spow[0]", ((t.lookup .spow).getD #[])[0]? == some (junk (.mem .spow 0))),
           ("code: rest of the data", d == input.setIfInBounds e (d.getD e 0)),
           ("code: variables", V.drop (V.length - 2) == V₀)]
  | _ => [("the block is a block", false)]

/-- **The linearization block computes `linStage`** (W5, `linearization_refines`): run on a store
    in which `X_MPTR` holds `x` and every other slot junk, it writes `x^(2^k - 1)` and `1 - x^(2^k)`
    at `QUOTIENT_MPTR`, changes no other word of the region `data` nor the first words of the other
    regions, and gives the variables back. -/
def linChecks (L : Midfall.Ir.LinPlan) (x : Fr r) : List Check :=
  let C : Ctx := { L := { region := fun _ => ⟨0, 0⟩, bounded := by simp }, F := [] }
  let xi := dataIx L.dataBase L.xMptr
  let qi := dataIx L.dataBase L.quotMptr
  let input := ((Array.range (max xi (qi + 1) + 3)).map fun i => junk (.mem .data i)).setIfInBounds
    xi (wd x)
  let V₀ : Vars := [("success", 1), ("r", rW)]
  let (a, b) := linStage L.k x
  let name := s!"linearization, k = {L.k}: "
  match runAll C [(Midfall.Ir.linearizationPC L).toACode] V₀ [(.data, input)] with
  | .error e => [(name ++ "the code " ++ e, false)]
  | .ok (V, t) =>
      let d := (t.lookup .data).getD #[]
      [(name ++ "x^(n-1)", d.getD qi 0 == wd a),
       (name ++ "1 - x^n", d.getD (qi + 1) 0 == wd b),
       (name ++ "nothing else", d == (input.setIfInBounds qi (wd a)).setIfInBounds (qi + 1) (wd b)),
       (name ++ "variables", V == V₀)]

/-- Some input of some lookup of the key has the denominator 0: `SomeDenominatorZero`, computed. -/
def someDenominatorZero (vk : VerifyingKey (Fr r) Toy) (tr : VerifierTrace (Fr r) Toy)
    (alg : Verifier.AlgebraRead (Fr r) Toy) : Bool :=
  vk.cs.lookups.toList.any fun l => l.inputExpressions.toList.any fun es =>
    match lookupDenominator tr alg es with
    | .ok v => v == 0
    | .error _ => false

/-- **Parts of the block alone**, each run on its own with the inputs in the store and junk
    elsewhere: `inputs_sem` (the lines that fill the table of a lookup's denominators, for every
    chunk of the key and for a made-up chunk of three inputs that share nothing) and
    `trashTerm_adds`. Checked: the values, that the variables in front are none of the outer names (`isOuter`), that
    nothing else of the regions `stack` and `numer` changes. -/
def partChecks (p : Plan) (Q : QuotientBlock) (rd : Reads (Fr r) Toy) (lg : Lagr (Fr r)) :
    Except String (List Check) := do
  let vk := toyKey p.input.vk
  let a := idInOf p.protocol vk rd lg
  let err {A : Type} (x : Except Gen.Quotient.CError A) := x.mapError fun e => s!"{repr e}"
  let ls ← err (Gen.Quotient.lookupPlans vk.cs vk.csDegree p.qWords)
  let ts ← err (Gen.Quotient.trashTerms vk.cs p.qWords)
  let C : Ctx := { L := { region := fun _ => ⟨0, 0⟩, bounded := by simp },
                   F := Q.helpers.map PFn.sig }
  let run (c : List PCode) (V : Vars) := semL C {} (Oracle.ordinary fun _ _ => none) (toACodeL c) V
    (Tables.store [(.data, dataOf p rd lg)])
  let P := p.quotientMap.toNativePlan
  let V₀ : Vars := [("y", wd rd.y), ("success", 1), ("r", rW)]
  let old (σ : Store) (k : Slot) : Bool := σ k == junk k
  let inputs (c : List (List Qvm.NExpr)) (ca : Array (Array (Expression (Fr r)))) : Bool :=
    let M := max c.length (Qvm.maxParallel ls)
    let V₁ := lkHead P M a ++ V₀
    match run (Qvm.inputsPC P c) V₁ with
    | .next V σ =>
        let n := V.length - V₁.length
        let fs := densT a ca
        V.drop n == V₁ && (V.take n).all (fun e => !isOuter e.1) &&
          fs.length == c.length &&
          (List.range fs.length).all (fun i => σ (.mem .stack i) == wd (fs.getD i 0)) &&
          (List.range (2 * M + 9)).all (fun i => old σ (.mem .stack (M + i))) &&
          old σ (.mem .numer 0)
    | _ => false
  let lookups := (ls.zip (chunkedT vk.cs vk.csDegree)).flatMap fun (l, la) =>
    let chunks := l.chunks.zip la.inputExpressionChunks.toList
    ("inputs", chunks.all fun (c, ca) => inputs c ca) ::
    (chunks.head?.bind fun (c, ca) => do
      let f ← c.head?
      let e ← ca[0]?
      return ("inputs, made up", inputs [f, l.table, f] #[e, la.tableExpressions, e])).toList
  let trash := (ts.zip (vk.cs.trashcans.toList.zip a.trash.toList)).map fun (q, t, ev) =>
    let V₁ : Vars := ("q_trash_tau", wd rd.trash) :: V₀
    let acc : Fr r := ((junk (.mem .numer 0)).toNat : ℕ)
    ("trash", match run [Qvm.trashTermPC P.toMainMap .horner q] V₁ with
      | .next V σ => V == V₁ && old σ (.mem .stack 0) &&
          σ (.mem .numer 0) == wd (acc * rd.y + trashVal a ev.trashEval t)
      | _ => false)
  return lookups ++ trash

/-- **The loops of a chunk** (`products_run`), for tables of 2 to 5 factors, some of them 0, and
    tables of three sizes. -/
def productsOk : Bool :=
  let C : Ctx := { L := { region := fun _ => ⟨0, 0⟩, bounded := by simp }, F := [] }
  let lists : List (List Nat) := [[1, 2], [0, 5], [0, 0], [3, 4, 5], [3, 0, 5], [7, 0, 0],
    [9, 8, 7, 6], [9, 0, 7, 6], [1, 2, 3, 4, 5]]
  lists.all fun l =>
    let fs : List (Fr r) := l.map fun n => (n : ℕ)
    [fs.length, fs.length + 1, 6].all fun M =>
      let σ : Store := Tables.store [(.stack, (fs.map wd).toArray)]
      let V : Vars := [("x", 5), ("r", rW)]
      match semL C {} (Oracle.ordinary fun _ _ => none) (toACodeL (Qvm.productsPC M fs.length)) V
        σ with
      | .next V' σ' =>
          V' == ("q_lookup_sum", wd (othersSum fs)) :: ("q_lookup_product", wd fs.prod) :: V &&
          (List.range 5).all fun i =>
            σ' (.mem .stack (3 * M + i)) == junk (.mem .stack (3 * M + i))
      | _ => false

/-- **The pieces of the block, each alone**, from the accumulators `A₀`, which are not 0: the main
    one, the buckets and the used powers are in the store, junk is elsewhere. Checked for each: it
    ends normally, its variables are as stated, the accumulators are those after its identities, no
    other word of the tables but the scratch has changed. -/
def pieceChecks (p : Plan) (Q : QuotientBlock) (D : QSteps) (rd : Reads (Fr r) Toy)
    (lg : Lagr (Fr r)) : List Check :=
  let vk := toyKey p.input.vk
  let cs := vk.cs
  let deg := vk.csDegree
  let a := idInOf p.protocol vk rd lg
  let C : Ctx := { L := { region := fun _ => ⟨0, 0⟩, bounded := by simp },
                   F := Q.helpers.map PFn.sig }
  let len := (Qvm.encodeProg Q.prog).length
  let nsel := Q.cfg.nsel
  let npow := Q.cfg.npow
  let A₀ : Accs r := ⟨12345, fun s => (s * s + 77 : ℕ)⟩
  let accs (A : Accs r) (start : Bool) : Tables :=
    let blank (r : RegionName) (n : Nat) := (r, (Array.range (n + 3)).map fun i => junk (.mem r i))
    let put (t : RegionName × Array U256) (l : List (Nat × U256)) :=
      (t.1, l.foldl (fun b w => b.setIfInBounds w.1 w.2) t.2)
    [put (blank .sel nsel) ((List.range nsel).map fun s => (s, wd (A.bucket s))),
     put (blank .numer 1) [(0, wd A.main)],
     put (blank .spow npow) (if start then [] else
       ((List.range npow).drop 1).map fun i => (i, wd (rd.y ^ i)))]
  let dat := dataOf p rd lg
  let V₀ : Vars := [("success", 1), ("r", rW)]
  let V₁ := regVars Q.cfg (wd rd.y) V₀
  let piece (name : String) (c : List PCode) (V : Vars) (ok : Vars → Bool) (t₀ : Tables)
      (A : Accs r) (out : Array U256) : Check :=
    let t : Tables := (.data, dat) :: (.stack, (Array.range (Q.cfg.nstack + 4)).map fun i =>
      junk (.mem .stack i)) :: t₀
    (name, match runAll C (toACodeL c) V t with
      | .error _ => false
      | .ok (V', t') => ok V' && t'.lookup .data == some out &&
          t'.drop 2 == accs A false &&
          ((t'.lookup .stack).getD #[])[Q.cfg.nstack + 3]? ==
            some (junk (.mem .stack (Q.cfg.nstack + 3))))
  let adds (name : String) (c : List PCode) (l : List (Item r)) : Check :=
    piece name c V₁ (· == V₁) (accs A₀ false) (A₀.foldAll rd.y l) dat
  let items := gateItems a cs D.program
  let k := D.forms.count .inline
  let pv := onMain (permIds a cs deg frDelta)
  let lv := onMain (lookupIds a cs deg)
  let inner (V : Vars) : Bool := V.drop (V.length - 2) == V₀ && look V "y" == some (wd rd.y) &&
    look V "r" == some rW
  let nat := nativeItems (D.forms.zip items)
  let e := dataIx p.layout.challengeMptr (p.layout.slot .quotientEval)
  let end' : Accs r := ⟨A₀.main, fun s => A₀.bucket s * rd.y ^ D.program.tails.getD s 0⟩
  [piece "prologue_sem" (Qvm.qRegsPC Q.cfg len ++ Qvm.qBucketsPC Q.cfg len ++
      Qvm.qPowersPC Q.cfg len) V₀ (· == V₁) (accs A₀ true) .zero dat,
   adds "inline_adds" Q.parts.inline (items.take k),
   ("native_adds", nat.zipIdx.all fun (i, j) => (adds "" (Q.parts.native (.ident j)) [i]).2),
   ("number of native gates", nat.length == D.native.length && nat.length == Q.cfg.nident),
   adds "permBody_adds" (Q.parts.native .perm) pv,
   adds "lookups_adds" (Q.parts.native .lookup) lv,
   piece "loop_adds" (Qvm.qVmRegsPC Q.cfg len ++
      [Qvm.qLoopPC Q.cfg Q.prog fun k => (Q.parts.native k).map .flush] ++ Qvm.qEpiloguePC) V₁ inner
      (accs A₀ false) (A₀.foldAll rd.y (items.drop k ++ pv ++ lv)) dat,
   adds "trash_adds" Q.parts.trash (onMain (trashIds a cs)),
   piece "finish_sem" (Qvm.qFinishPC Q.cfg len Q.parts.tails Q.parts.quotEval) V₁ inner
      (accs A₀ false) end' (dat.setIfInBounds e (wd (-A₀.main)))]

/-! ### Facts about the plan and the compiler -/

/-- **The facts about the plan** that the library proves (`quotFacts`, `places_plan`,
    `gate_targets`, `trashIds_eq`) and that the tasks `permSizes`, `lkRels`, `permVals_eq`,
    `lookupIds_length` (`counts_eq`) and `collect_ok` state, each evaluated. `a` are the values of
    the identities. -/
def facts (p : Plan) (Q : QuotientBlock) (D : QSteps) (vk : VerifyingKey (Fr r) Toy)
    (a : IdIn (Fr r)) : Except String (List Check) := do
  let cs := vk.cs
  let deg := vk.csDegree
  let P := D.program
  let pp := D.perm
  let ls := D.lookups
  let A := permArgOf a cs deg frDelta
  let len := (Qvm.encodeProg Q.prog).length
  let sels := p.protocol.selectors.length
  let powers := Q.cfg.npow
  let chunks := chunkedT cs deg
  let n ← (Gen.Quotient.countsOf cs deg).mapError fun e => s!"{repr e}"
  let M := p.quotientMap
  let L := p.qWords.toQLayout
  -- every address that the layout gives, for the columns below 200 and the rotations from -4 to 4
  let places (f : Nat → Int → Option Nat) : Bool := (List.range 200).all fun c =>
    (List.range 9).all fun i => (f c ((i : Int) - 4)).all fun q =>
      M.dataBase ≤ q && q < M.sel && (q - M.dataBase) % 32 == 0
  let found (f : Nat → Int → Option Nat) (qs : List (Nat × Int)) : Bool :=
    qs.all fun q => (f q.1 q.2).isSome
  return [
    ("len", len == P.bytes.length), ("base", Q.cfg.dataAddr len == M.dataBase),
    ("sel", Q.cfg.selAddr len == M.sel), ("stack", Q.cfg.stackAddr len == M.stack),
    ("yIdx", Q.cfg.yIdx == slotIx p .y), ("nsel", Q.cfg.nsel == sels),
    ("cols", p.protocol.selectors == Gen.Quotient.selectorCols cs),
    ("tails", P.tails.length == sels), ("nopow", sels != 0 || powers == 0),
    ("scratch", Gen.Quotient.scratchWords pp ls ≤ Q.cfg.nstack),
    ("gaps", P.gaps.all fun g => g.getD 0 == 0 || g.getD 0 < powers),
    ("tailPow", P.tails.all fun g => g == 0 || g < powers),
    ("QCfg.ok", Q.cfg.ok len), ("Qvm.wf", Qvm.wf Q.cfg Q.prog),
    ("places", places L.fixed && places L.advice && places L.committed &&
      places fun c _ => L.challenge c),
    ("places are found", found L.advice (cs.adviceQueries.toList.map fun q =>
        (q.1.index, q.2.int)) &&
      found (fun c _ => L.challenge c) ((List.range cs.numChallenges).map (·, 0))),
    ("gate_targets", (gateIdsT a cs).map (·.1) == P.gates.map (·.target)),
    ("inline first", D.forms.take (D.forms.count .inline) ==
      List.replicate (D.forms.count .inline) .inline),
    ("counts", (permIds a cs deg frDelta).length == n.perm && (lookupIds a cs deg).length ==
      n.lookup && (trashIds a cs).length == n.trash && a.trash.size == cs.trashcans.size),
    ("trash closed form", trashIds a cs == (a.trash.toList.zip cs.trashcans.toList).map fun t =>
      trashVal a t.1.trashEval t.2),
    ("perm n", A.vals.length == pp.n && A.sigmas.length == pp.n),
    ("perm m", A.zs.length == pp.m && pp.m == (pp.n + pp.chunk - 1) / pp.chunk),
    ("perm chunk", A.chunk == pp.chunk && 0 < pp.chunk),
    ("perm delta", pp.delta == A.delta.val),
    ("perm last", (List.range pp.m).all fun s =>
      (A.zs.getD s (0, 0, none)).2.2.isSome == decide (s + 1 < pp.m)),
    ("perm closed form", permIds a cs deg frDelta == permVals A),
    ("lookups", ls.length == chunks.length && ls.length == a.lookups.size),
    ("lookup chunks", (ls.zip (chunks.zip a.lookups.toList)).all fun (l, la, ev) =>
      l.hs.length == l.chunks.length && l.chunks.all (· != []) &&
        l.hs.length == ev.helperEvals.size &&
        l.chunks.length == la.inputExpressionChunks.size),
    ("last query", p.protocol.queries.getLast? == some (none, 0))]

/-! ### Cases -/

/-- The hash with the challenge `old` replaced by `new`. -/
def replaced (old new : Fr r) : Hash := fun b =>
  let d := keccak256 b
  if (frOfDigest d : Fr r) = old then BitVec.ofNat 256 new.val else d

/-- **One circuit, one hash, one list of messages.** The last component: how `linearizeAt`
    ended. -/
def refChecks (p : Plan) (Q : QuotientBlock) (D : QSteps) (words : Bool) (H : Hash)
    (ms : List (Msg (Fr r) Toy)) : Except String (List Check × String) := do
  let I := p.input
  let vk := toyKey I.vk
  let F := Features.of I.render
  let inst := publicInputs I.ni
  let some rd := transcriptT toyCodec H p vk.transcriptRepr inst ms | throw "transcriptT is none"
  let ((tr, alg), _) ← (runUpToAlgebra toyEnv H F vk inst (msgsWire toyEnv ms)).mapError faultText
  let some lg := lagrangeT p vk inst rd | throw "x is in the domain"
  let q := quotientT p vk frDelta rd lg
  let lin := linStage p.protocol.k rd.x
  let ids := identsT (idInOf p.protocol vk rd lg) vk.cs vk.csDegree frDelta
  let pure' := ("number of buckets", q.buckets.length == p.protocol.selectors.length) ::
    (← facts p Q D vk (idInOf p.protocol vk rd lg))
  let parts ← partChecks p Q rd lg
  let code := if words then wordChecks p Q rd lg q ++ parts ++ pieceChecks p Q D rd lg ++
    linChecks p.lin rd.x ++ linChecks { p.lin with k := 0 } rd.x else []
  let zero := someDenominatorZero vk tr alg
  match linearizeAt toyEnv F vk inst tr alg with
  | .ok qs => return (("linearize_panics_iff: no denominator 0", !zero) :: pure' ++
      matchChecks p vk rd q lin qs ++ code, s!"{ids.length} identities")
  | .error e => return (("linearize_err", (e matches .panic _) && faultText e ==
      s!"panic {lookupInvertSite}") :: ("linearize_panics_iff: a denominator 0", zero) :: pure' ++
      code, faultText e)

/-- **The cases of a circuit**: random; `y = 0`; `x = 0`; all evaluations 0; a denominator of the
    first lookup made 0 by the choice of `beta`. -/
def cases (p : Plan) : Except String (List (String × Hash × List (Msg (Fr r) Toy))) := do
  let I := p.input
  let vk := toyKey I.vk
  let inst := publicInputs I.ni
  let ms := randomMsgs 1 (schedule I.vk (Features.of I.render))
  let some rd := transcriptT toyCodec keccak256 p vk.transcriptRepr inst ms
    | throw "transcriptT is none"
  let zero := ms.map fun | .fr _ => .fr 0 | m => m
  let lg : Lagr (Fr r) := (lagrangeT p vk inst rd).getD ⟨0, 0, 0, 0, 0⟩
  let a := idInOf p.protocol vk rd lg
  let den := (chunkedT vk.cs vk.csDegree).head?.bind fun l => l.inputExpressionChunks[0]?.bind
    fun c => (densT a c).head?
  return [("random", keccak256, ms), ("random 2", keccak256,
      randomMsgs 2 (schedule I.vk (Features.of I.render))),
    ("y = 0", replaced rd.y 0, ms), ("x = 0", replaced rd.x 0, ms),
    ("evaluations 0", keccak256, zero)] ++ match den with
      | some d => [("a denominator 0", replaced rd.beta (rd.beta - d), ms)]
      | none => []

/-! ### Keys that no circuit has -/

/-- **Changed keys**, made from the key of a circuit, each with "must the planner refuse it?". It
    must when the public instance column has no query, when the first advice column of the
    permutation has another phase there than in its query, and when the barycentric weight is not
    `1 / 2^k`: the comparison with the Reference is false for the three.

    The fourth key has eight gate identities, only the last one with a simple selector, and no
    other identity (four are inline, three native, the last one is bytecode): it needs no power of
    `y`, so the table of powers is empty. The planner may accept it, and then it must pass the
    other checks. -/
def mutants (I : GenInput) : List (String × Bool × GenInput) :=
  let cs := I.vk.cs
  let withCs (c : ConstraintSystem (Fr r)) : GenInput := { I with vk := { I.vk with cs := c } }
  let noInst := { cs with instanceQueries := cs.instanceQueries.filter fun q => q.1.index = 0 }
  let i := cs.permutation.columns.toList.findIdx fun c => c.columnType matches .advice _
  let cols := cs.permutation.columns.mapIdx fun j c => if j = i then
      { c with columnType := .advice ⟨⟨7⟩⟩ } else c
  let phase := { cs with permutation := { cs.permutation with columns := cols } }
  let five := (cs.gates.toList.find? fun g => g.queriedSelectors.any (·.isSimple)).bind fun g =>
    cs.adviceQueries[0]?.map fun q =>
    let e : Expression (Fr r) := .advice ⟨some 0, q.1.index, q.2, ⟨0⟩⟩
    let h := (List.range 12).foldl (fun a _ => .sum a e) e
    { cs with
      gates := #[{ g with polys := #[e, e, e, e, h, h, h], queriedSelectors := #[] },
        { g with polys := #[e] }]
      permutation := { cs.permutation with columns := #[] }, lookups := #[], trashcans := #[] }
  let weight := { I.vk.domain with barycentricWeight := I.vk.domain.barycentricWeight + 1 }
  -- a permutation without an advice column has no key of the second kind
  (if i < cs.permutation.columns.size then
    [("a column with another phase", true, withCs phase)] else []) ++
  [("no query of the public column", true, withCs noInst),
    ("another barycentric weight", true, { I with vk := { I.vk with domain := weight } })]
    ++ (five.map fun c => ("one selector, no power", false, { I with vk := { I.vk with
      cs := c, permutation := { I.vk.permutation with commitments := #[] } } })).toList

/-- **What happens with a key**: refused by the planner; or accepted, and then how `linearizeAt`
    ends on random messages, with and without the feature of the committed instances. -/
def fate (I : GenInput) : String :=
  match qPlan I with
  | .error e => s!"refused, {e}"
  | .ok (p, Q, _) =>
    let vk := toyKey I.vk
    let inst := publicInputs I.ni
    let end' (F : Features) : String :=
      match transcriptT toyCodec keccak256 p vk.transcriptRepr inst
          (randomMsgs 1 (schedule I.vk (Features.of I.render))) with
      | none => "transcriptT is none"
      | some rd => match linearizeAt toyEnv F vk inst (traceOf p.protocol vk rd)
            (algebraOf p.protocol vk inst rd) with
          | .ok _ => "ok"
          | .error e => faultText e
    let F := Features.of I.render
    s!"accepted, {Q.prog.length} instructions, {Q.cfg.npow} powers, Qvm.wf {
      Qvm.wf Q.cfg Q.prog}; linearizeAt: {end' F}; {
      ""}without committed instances: {end' { F with committedInstances := false }}"

/-! ### The recorded proof -/

/-- The recorded values with a name, in order. -/
def named (trace : JValue) (names : List String) : Except String (List Bytes) := do
  let es ← jArray trace "solidity_trace"
  let vs ← es.toList.mapM fun e => do return (← jString e "name", ← jString e "data_hex")
  (vs.filter fun v => names.contains v.1).mapM fun v => jHexBytes v.2 (v.2.length / 2)

/-- The messages of proof bytes with the given kinds, over the real curve. -/
def messagesOf : List WireSlot → Bytes → Nat → Option (List (Msg (Fr r) Instances.G1Affine))
  | [], b, i => if i = b.size then some [] else none
  | .g1 :: K, b, i => do
      let P ← Instances.g1AffineCodec.ofCompressed? (← bytesTake b i 48)
      return .g1 P :: (← messagesOf K b (i + 48))
  | .fr :: K, b, i => do
      let a ← frOfRepr? (← bytesTake b i 32)
      return .fr a :: (← messagesOf K b (i + 32))

/-- **The recorded proof**: the values of `lagrangeT` and `quotientT` against the contract's. -/
def bundleChecks (p : Plan) (inst trace : JValue) (proof : Bytes) :
    Except String (List Check) := do
  let c := Instances.g1AffineCodec
  let I := p.input
  let (_, cols) ← parseInstances inst
  let some col := cols[0]? | .error "no public column"
  let pub : Array (Fr r) := col.map fun b => ((bytesToNatBE b : ℕ) : Fr r)
  let some ms := messagesOf (schedule I.vk (Features.of I.render)) proof 0
    | .error "the proof's messages"
  let one : One Instances.G1Affine := ⟨⟨true, 0, 0⟩⟩
  let some rd := @transcriptT r _ _ one c keccak256 p I.vk.transcriptRepr pub ms
    | .error "transcriptT is none"
  let vk : VerifyingKey (Fr r) Instances.G1Affine :=
    { domain := I.vk.domain, fixedCommitments := #[], permutation := ⟨#[]⟩, cs := I.vk.cs
      csDegree := I.vk.csDegree, transcriptRepr := I.vk.transcriptRepr }
  let some lg := lagrangeT p vk pub rd | .error "x is in the domain"
  let q := quotientT p vk frDelta rd lg
  let ids := identsT (idInOf p.protocol vk rd lg) vk.cs vk.csDegree frDelta
  let fr (name : String) (vs : List (Fr r)) : Except String Check := do
    let rec' ← named trace [name]
    return (s!"{name} ({rec'.length})", rec'.length > 0 && rec' == vs.map frToInputBE)
  return [← fr "x_n" [lg.xn], ← fr "l_0" [lg.l0], ← fr "l_last" [lg.lLast],
    ← fr "l_blind" [lg.lBlind], ← fr "instance_eval" [lg.instEval],
    ← fr "quotient_identity_eval" (ids.map (·.2)), ← fr "quotient_numerator" [-q.eval],
    ← fr "selector_fold" q.buckets, ← fr "linearization_expected_eval" [q.eval]]

/-- Print the failures of a list of checks; how many there are. -/
def report (name : String) (cs : List Check) : IO Nat := do
  let wrong := cs.filter (!·.2)
  IO.println s!"{name}: {cs.length} checks{
    if wrong.isEmpty then " hold" else s!": FAIL {wrong.map (·.1)}"}"
  (← IO.getStdout).flush
  return wrong.length

end Midfall.Corpus.QuotientStage

open Midfall Midfall.Corpus Midfall.Corpus.QuotientStage in
/-- See the module docstring. -/
def Midfall.Corpus.QuotientStage.main (args : List String) : IO UInt32 := do
  let root :: bundle :: only := args
    | IO.eprintln "usage: QuotientStage <corpus/pin-outputs> <bundle of poseidon> [circuit …]"
      return 2
  let mut bad := 0
  let mut done : List String := []
  let mut poseidon : Option Midfall.Gen.Plan := none
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "Halo2Verifier.sol").pathExists do continue
    -- A variant whose key is the one of its base circuit has no key file of its own.
    unless ← (d.path / "vk.json").pathExists do continue
    unless only.isEmpty || only.contains d.fileName do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c => match qPlan c.input with
      | .error e => IO.println s!"{c.name}: {e}"
      | .ok (p, Q, D) =>
          done := c.name :: done
          if c.name == "poseidon" then poseidon := some p
          IO.println s!"{c.name}: {Q.prog.length} instructions, {repr p.quotient}, wf {
            Midfall.Ir.Qvm.wf Q.cfg Q.prog}, helpers {Q.helpers.map (·.name)}"
          match QuotientStage.cases p with
          | .error e => IO.println s!"  FAIL {e}"; bad := bad + 1
          | .ok l => for (n, H, ms) in l do
              match refChecks p Q D true H ms with
              | .error e => IO.println s!"  {n}: stops, {e}"
              | .ok (cs, how) => bad := bad + (← report s!"  {n} ({how})" cs)
          IO.println s!"  the key: {QuotientStage.fate c.input}"
          for (n, refuse, I) in QuotientStage.mutants c.input do
            IO.println s!"  mutant, {n}: {QuotientStage.fate I}"
            if let .ok (p', Q', D') := qPlan I then
              if refuse then IO.println s!"  FAIL: accepted"; bad := bad + 1
              match QuotientStage.cases p' with
              | .error e => IO.println s!"  FAIL {e}"; bad := bad + 1
              | .ok l => for (m, H, ms) in l do
                  match refChecks p' Q' D' true H ms with
                  | .error e => IO.println s!"    {m}: stops, {e}"
                  | .ok (cs, how) => bad := bad + (← report s!"    {m} ({how})" cs)
  bad := bad + (← report "the loops of a chunk" [("products_run", QuotientStage.productsOk)])
  if let some p := poseidon then
    let js (n : String) := do return jParse (← IO.FS.readFile (System.FilePath.mk bundle / n))
    let inst ← js "instances.json"
    let trace ← js "trace.json"
    let proof ← IO.FS.readBinFile (System.FilePath.mk bundle / "proof.bin")
    match (do QuotientStage.bundleChecks p (← inst) (← trace) proof) with
    | .error e => IO.println s!"{bundle}: FAIL {e}"; bad := bad + 1
    | .ok l =>
        for x in l do IO.println s!"  {x.1}: {if x.2 then "equal" else "DIFFERENT"}"
        bad := bad + (← report bundle l)
  bad := bad + (← missing root only done (·.ownPlanned))
  IO.println s!"{done.length} circuits, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1
