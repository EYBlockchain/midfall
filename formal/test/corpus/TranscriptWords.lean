import Corpus
import ToyPairing
import Conformance.Bundle
import Midfall.Proofs.Algebra.Meaning.Transcript
import Midfall.Proofs.Algebra.Stages.TranscriptCode

/-!
# TranscriptWords: the statements about the transcript's code, run on its meaning

## Purpose
Tests the group W2 (docs/STAGES.md §6): the meaning (`semL`) of the code that the
generator makes for the transcript section, part by part and as a whole, against the typed walk.

    .lake/build/bin/midfall-stages transcript-words corpus/pin-outputs \
      corpus/conformance/poseidon-testsrs

## Main definitions
* `step`: the conclusion of `WalkStep` for one part, computed: a normal end, the next cut
  (`AtWalk`), the part's result in memory, and no slot changed outside the part's set.
* `parts`: every part, one after the other, from the entry of the section.
* `whole`: `transcript_refines` on the whole section: `RepReads`, the flags, the frame.
* `corners`: the parts on sizes that no recorded circuit has: no point, no evaluation, a lookup
  without helper, a phase without challenges before one with, a cut from other words of the buffer.

The store at the entry has a different word in every slot, except the key's digest. So a part that
reads a word that it should not read, or leaves one out, fails.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Corpus` and `ToyPairing`. The recorded proof runs with its recorded calldata and the real
codec. The sizes of the quotient's program are 0: they move addresses, not the walk.

## References
`Midfall/Proofs/Algebra/Stages/TranscriptRel.lean`, `TranscriptCode.lean`.
-/

set_option autoImplicit false

namespace Midfall.Corpus.TranscriptWords

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Lowering Midfall.Reference
open Midfall.Conformance Midfall.Proofs.Algebra.Stages Midfall.Proofs.Algebra Midfall.Ir
open Midfall.Gen (Plan ProtocolPlan)

/-- A named check. -/
abbrev Check := String × Bool

/-! ### The relations, computed -/

section Rel
variable {G : Type} [One G] (g1 : G1Codec G)

/-- `∀ i < n, c i`. -/
def allB (n : ℕ) (c : ℕ → Bool) : Bool := (List.range n).all c

/-- `RepPt`, in `data`. -/
def ptB (i : ℕ) (Q : G) (σ : Store) : Bool :=
  allB 4 fun j => σ (.mem .data (i + j)) == ptWord g1 Q j

/-- `PtsAt`. -/
def ptsB (i : ℕ) (l : List G) (σ : Store) : Bool :=
  allB l.length fun k => ptB g1 (i + 4 * k) (l.getD k 1) σ

/-- `WordsAt`. -/
def wordsB (i : ℕ) (l : List (Fr r)) (σ : Store) : Bool :=
  allB l.length fun k => σ (.mem .data (i + k)) == wd (l.getD k 0)

/-- `LookupsAt`. -/
def lookupsB (h z : ℕ) (ns : List ℕ) (l : List G) (σ : Store) : Bool :=
  allB ns.length fun i =>
    (allB (ns.getD i 0) fun j => ptB g1 (h + 4 * ((ns.take i).sum + j))
      (l.getD ((ns.take i).sum + i + j) 1) σ) &&
    ptB g1 (z + 4 * i) (l.getD ((ns.take (i + 1)).sum + i) 1) σ

/-- `TraceAt`: the lengths determine the sections. -/
def traceB (tp : TranscriptPlan) (a : FirstReads (Fr r) G) (σ : Store) : Bool :=
  let nl := tp.totalHelpers + tp.numLookups
  let (adv, l) := a.pts.splitAt tp.totalAdvices
  let (ms, l) := l.splitAt tp.numLookups
  let (zs, l) := l.splitAt tp.numPermutationZs
  let (lk, ts) := l.splitAt nl
  a.pts.length == tp.totalAdvices + tp.numLookups + tp.numPermutationZs + nl + tp.numTrashcans &&
    a.user.length == tp.numUserChallenges && ptsB g1 (tp.dIx tp.commsMptrBase) adv σ &&
    ptsB g1 (tp.dIx tp.lookupMBase) ms σ && ptsB g1 (tp.dIx tp.permZBase) zs σ &&
    lookupsB g1 (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase) tp.lookupHelpers lk σ &&
    ptsB g1 (tp.dIx tp.trashcanBase) ts σ && wordsB 0 a.user σ &&
    wordsB (tp.chIdx 0) [a.theta, a.beta, a.gamma, a.trash, a.y] σ

/-- `BodyAt`. -/
def bodyB (tp : TranscriptPlan) (a : FirstReads (Fr r) G) (σ : Store) : Bool :=
  let (pts, limbs) := a.pts.splitAt (a.pts.length - tp.numQuotients)
  traceB g1 tp { a with pts } σ && limbs.length == tp.numQuotients &&
    a.evals.length == tp.numEvals && ptsB g1 (tp.dIx tp.quotientBase) limbs σ &&
    σ (.mem .data (tp.chIdx 5)) == wd a.x && wordsB (tp.dIx tp.reversedEvalsMptr) a.evals σ

/-- `QEvalsAt`. -/
def qEvalsB (env : ExecEnv) (tp : TranscriptPlan) (o : ℕ) (l : List (Fr r)) (σ : Store) : Bool :=
  σ (.mem .data (tp.dIx tp.qEvalCptrMptr)) == BitVec.ofNat 256 o &&
    allB l.length fun i => wordFrom env.calldata (o + 32 * i) == wd (l.getD i 0)

/-- `OpenAt`. -/
def openB (env : ExecEnv) (tp : TranscriptPlan) (b : OpenReads (Fr r) G) (σ : Store) : Bool :=
  wordsB (tp.chIdx 6) [b.x1, b.x2, b.x3, b.x4] σ && ptB g1 (tp.dIx tp.fComMptr) b.fCom σ &&
    ptB g1 (tp.dIx tp.piMptr) b.pi σ && b.qEvals.length == tp.numPointSets &&
    qEvalsB env tp (tp.numInstanceCptr - 128 - 32 * tp.numPointSets) b.qEvals σ

/-- `AtWalk`. -/
def walkB (env : ExecEnv) (tp : TranscriptPlan) (s : Sponge (Fr r) G) (w : ℕ) (V : Vars)
    (σ : Store) : Bool :=
  let rest := encodeContractProof g1 s.rest
  let o := tp.numInstanceCptr - rest.size
  look V "success" == some 1 && look V "r" == some rW &&
    look V "buf_len" == some (BitVec.ofNat 256 (tp.transcriptMptr + 32 * w)) &&
    Midfall.Ir.Bytes.wordsBytes (fun j => σ (.mem .tr j)) w == s.state.data.toList &&
    decide (rest.size ≤ tp.numInstanceCptr) && look V "proof_cptr" == some (BitVec.ofNat 256 o) &&
    (env.calldata.drop o).take rest.size == rest.data.toList

/-- `RepReads`, field by field. `m` is `p.layout`: computing it anew at each use takes minutes, so
    `slotIx`, `datIx` and `evalPtr` are written out with it. -/
def repReadsB (env : ExecEnv) (p : Plan) (m : Gen.LayoutPlan) (rd : Reads (Fr r) G) (σ : Store) :
    List Check :=
  let P := p.protocol
  let ix (a : ℕ) : ℕ := dataIx m.challengeMptr a
  let at' (s : Gen.ThetaSlot) (v : Fr r) : Bool := σ (.mem .data (ix (m.slot s))) == wd v
  [("coms", P.commitments.all fun c => match Gen.comRef m P (some c) with
     | .point a => ptB g1 (ix a) (rd.ptNamed P (.com c)) σ
     | _ => false),
   ("limbs", allB P.limbs fun i => ptB g1 (ix (m.quotientLimbBase + Gen.g1Bytes * i))
     (rd.ptNamed P (.limb i)) σ),
   ("fCom", ptB g1 (ix (m.slot .fCom)) (rd.ptNamed P .fCom) σ),
   ("pi", ptB g1 (ix (m.slot .pi)) (rd.ptNamed P .pi) σ),
   ("evals", allB P.evals.length fun i =>
     σ (.mem .data (ix (m.evalsMptr + 32 * i))) == wd (rd.evals.getD i 0)),
   ("user", allB m.userChallenges fun i => σ (.mem .data i) == wd (rd.user.getD i 0)),
   ("challenges", at' .theta rd.theta && at' .beta rd.beta && at' .gamma rd.gamma &&
     at' .trash rd.trash && at' .y rd.y && at' .x rd.x && at' .x1 rd.x1 && at' .x2 rd.x2 &&
     at' .x3 rd.x3 && at' .x4 rd.x4),
   ("qCptr", σ (.mem .data (ix (m.window .qEvalCptr))) ==
     BitVec.ofNat 256 m.qEvalsCptr),
   ("qEvals", allB p.sets.length fun i =>
     wordFrom env.calldata (m.qEvalsCptr + 32 * i) == wd (rd.qEvals.getD i 0))]

end Rel

/-! ### The sets of slots, computed -/

/-- `TrW`. -/
def trB (t : ℕ) : Slot → Bool
  | .mem r j => r == .tr && decide (j < t)
  | _ => false

/-- `DataW`. -/
def dataB (i n : ℕ) : Slot → Bool
  | .mem r j => r == .data && decide (i ≤ j ∧ j < i + n)
  | _ => false

/-- `traceW`. -/
def traceWB (tp : TranscriptPlan) (k : Slot) : Bool :=
  (phaseTops (6 + tp.numInstances) tp.userPhases ++ [1, 1 + 4 * tp.numLookups,
      1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups),
      1 + 4 * tp.numTrashcans]).any (trB · k) ||
    dataB 0 tp.numUserChallenges k || dataB (tp.chIdx 0) 5 k ||
    dataB (tp.dIx tp.commsMptrBase) (4 * (tp.totalAdvices + tp.numLookups + tp.numPermutationZs +
      tp.totalHelpers + tp.numLookups + tp.numTrashcans)) k

/-- `algebraW`. -/
def algebraWB (tp : TranscriptPlan) (k : Slot) : Bool :=
  [1 + 4 * tp.numQuotients, 1 + tp.numEvals].any (trB · k) || dataB (tp.chIdx 5) 1 k ||
    dataB (tp.dIx tp.quotientBase) (4 * tp.numQuotients) k ||
    dataB (tp.dIx tp.reversedEvalsMptr) tp.numEvals k

/-- `openW`. -/
def openWB (tp : TranscriptPlan) (k : Slot) : Bool :=
  [5, 1 + tp.numPointSets].any (trB · k) || dataB (tp.chIdx 6) 4 k ||
    dataB (tp.dIx tp.fComMptr) 4 k || dataB (tp.dIx tp.piMptr) 4 k ||
    dataB (tp.dIx tp.qEvalCptrMptr) 1 k

/-- `transcriptW`, with `tp` for `p.transcript` and `m` for `p.layout`. -/
def transcriptWB (tp : TranscriptPlan) (m : Gen.LayoutPlan) (k : Slot) : Bool :=
  let ix (a : ℕ) : ℕ := dataIx m.challengeMptr a
  (trTops tp).any (trB · k) || dataB 0 (m.userChallenges + 10) k ||
    dataB (ix (m.slot .fCom)) 4 k || dataB (ix (m.slot .pi)) 4 k ||
    dataB (ix (m.window .qEvalCptr)) 1 k ||
    dataB (ix m.evalsMptr) (m.numEvals + 4 * m.commitmentG1s) k

/-- The slots looked at for a frame: more than the section can reach. -/
def watched (tp : TranscriptPlan) : List Slot :=
  let top := 40 + (tp.dIx tp.quotientBase) + 4 * tp.numQuotients
  let tr := 40 + (trTops tp).foldl max 0
  (List.range top).map (.mem .data) ++ (List.range tr).map (.mem .tr) ++
    (List.range 40).flatMap fun j => [.mem .vk j, .mem .inv j, .mem .ch j, .mem .adv j,
      .mem .evals j, .mem .msm j]

/-- A store without a meaning: the words of a region are all different, and large. -/
def junk : Store := fun
  | .mem r i =>
    BitVec.ofNat 256 (((toString r).hash.toNat + 1) * 2 ^ 180 + (i + 1) * 0x9e3779b97f4a7c15)
  | .var _ => 0

/-- The words of `data` and of `tr` in a store, as far as they are watched. This is a value, not a
    function: a function that made the tables would make them again at every read. -/
def tables (ks : List Slot) (σ : Store) : Array U256 × Array U256 :=
  let row (r : RegionName) : Array U256 :=
    let n := (ks.map fun | .mem r' i => if r' = r then i + 1 else 0 | .var _ => 0).foldl max 0
    (Array.range n).map fun i => σ (.mem r i)
  (row .data, row .tr)

/-- The store with these tables; `σ` everywhere else. On the watched slots it is the store that the
    tables were made from, and reading it takes no replay of the writes. -/
def ofTables (T : Array U256 × Array U256) (σ : Store) : Store
  | .mem r i =>
      if r = .data then T.1.getD i (σ (.mem r i))
      else if r = .tr then T.2.getD i (σ (.mem r i)) else σ (.mem r i)
  | k => σ k

/-! ### Running a part -/

/-- The context: the helper functions of the section. The layout is not looked at. -/
def ctxOf (tp : TranscriptPlan) : Ctx :=
  ⟨Layout.ofRegions [] none rfl, [(transcriptInitPF tp.transcriptMptr).sig, (commonWordPF 0).sig,
    (g1PF 0).sig, (squeezePF tp.transcriptMptr 0 .data 0).sig]⟩

/-- The environment of a call with this calldata. -/
def envOf (cd : Bytes) : ExecEnv := callEnv {} keccak256 0 cd

/-- A cut: the typed sponge, the words in the buffer, the variables, the store. -/
structure Cut (G : Type) where
  /-- The typed state. -/
  s : Sponge (Fr r) G
  /-- The words in the buffer. -/
  w : ℕ
  /-- The variables. -/
  V : Vars
  /-- The store. -/
  σ : Store

section Run
variable {G : Type} [One G] (g1 : G1Codec G) (env : ExecEnv) (tp : TranscriptPlan)

/-- **The conclusion of `WalkStep`**, computed, and the cut after the part. No precompile
    answers. -/
def step {A : Type} (name : String) (W : Slot → Bool) (f : SpongeM (Fr r) G A) (w' : ℕ)
    (O : A → Sponge (Fr r) G → Store → Bool) (code : List ACode) (c : Cut G) :
    List Check × Option (A × Cut G) :=
  if ¬ walkB g1 env tp c.s c.w c.V c.σ then ([(name ++ ": the cut before", false)], none) else
  match f.run c.s, semL (ctxOf tp) env (.ordinary fun _ _ => none) code c.V c.σ with
  | some (a, s'), .next V' σ =>
      let ks := watched tp
      let T := tables ks σ
      let σ' := ofTables T σ
      ([(name ++ ": the cut after", walkB g1 env tp s' w' V' σ'), (name ++ ": result", O a s' σ'),
        (name ++ ": frame", ks.all fun k => W k || σ' k == c.σ k)], some (a, ⟨s', w', V', σ'⟩))
  | none, _ => ([(name ++ ": the typed walk", false)], none)
  | _, _ => ([(name ++ ": a normal end", false)], none)

/-- Record the checks of a step. -/
def record {A : Type} (x : List Check × Option A) : OptionT (StateM (List Check)) A := do
  modify (· ++ x.1)
  match x.2 with
  | some a => return a
  | none => failure

/-- **Every part, in the order of the section**, from the entry. -/
def parts (digest : Fr r) (inst : Array (Fr r)) (ms : List (Msg (Fr r) G)) :
    OptionT (StateM (List Check)) Unit := do
  let ni := tp.numInstances
  let σ₀ := junk.set (.mem .vk 0) (wd digest)
  let V₀ : Vars := [("success", 1), ("r", rW), ("vk", 0x1234)]
  let ks := watched tp
  -- head
  let some ((), s) := (headT g1 digest inst).run ⟨Bytes.empty, ms⟩ | failure
  let .next V σ := semL (ctxOf tp) env (.ordinary fun _ _ => none) (headCode tp) V₀ σ₀
    | record ([("head: a normal end", false)], none)
  let T := tables ks σ
  let σ := ofTables T σ
  record ([("head: the cut after", walkB g1 env tp s (6 + ni) V σ),
    ("head: frame", ks.all fun k => trB (6 + ni) k || σ k == σ₀ k)], some ())
  let sq (cn : String) (k : ℕ) (c : Cut G) : OptionT (StateM (List Check)) (Cut G) := do
    let (_, c) ← record (step g1 env tp s!"squeeze {cn}"
      (fun s => trB 1 s || dataB (tp.chIdx k) 1 s) (squeezeT keccak256) 1
      (fun a _ σ => σ (.mem .data (tp.chIdx k)) == wd a)
      (squeezeCode tp cn k c.w) c)
    return c
  let pts (wk cn : String) (base n : ℕ) (c : Cut G) : OptionT (StateM (List Check)) (Cut G) := do
    let (_, c) ← record (step g1 env tp s!"points {wk}"
      (fun k => trB (c.w + 4 * n) k || dataB (tp.dIx base) (4 * n) k) (timesT (pointT g1) n)
      (c.w + 4 * n) (fun l _ σ => l.length == n && ptsB g1 (tp.dIx base) l σ)
      (pointsCode tp wk cn base n c.w) c)
    return c
  let pt (cn : String) (a : ℕ) (c : Cut G) : OptionT (StateM (List Check)) (Cut G) := do
    let (_, c) ← record (step g1 env tp s!"point {cn}" (fun k => trB 5 k || dataB (tp.dIx a) 4 k)
      (pointT g1) 5 (fun Q _ σ => ptB g1 (tp.dIx a) Q σ) (pointCode tp cn a 1) c)
    return c
  -- the phases
  let (_, c) ← record (step g1 env tp "phases"
    (fun k => (phaseTops (6 + ni) tp.userPhases).any (trB · k) || dataB 0 tp.numUserChallenges k ||
      dataB (tp.dIx tp.commsMptrBase) (4 * tp.totalAdvices) k)
    (phasesT g1 keccak256 (tp.userPhases.map fun u => (u.adviceCount, u.numChallenges)))
    (phasesEnd (6 + ni) tp.userPhases)
    (fun a _ σ => a.1.length == tp.totalAdvices && a.2.length == tp.numUserChallenges &&
      ptsB g1 (tp.dIx tp.commsMptrBase) a.1 σ && wordsB 0 a.2 σ) (phasesCode tp) ⟨s, 6 + ni, V, σ⟩)
  let c ← sq "THETA_MPTR" 0 c
  let c ← pts "lookup_m_walk" "LOOKUP_M_COMMS_MPTR_BASE" tp.lookupMBase tp.numLookups c
  let c ← sq "BETA_MPTR" 1 c
  let c ← sq "GAMMA_MPTR" 2 c
  let c ← pts "perm_z_walk" "PERM_Z_COMMS_MPTR_BASE" tp.permZBase tp.numPermutationZs c
  let wl := 1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups)
  let (_, c) ← record (step g1 env tp "lookups"
    (fun k => trB wl k || dataB (tp.dIx tp.lookupHelperBase) (4 * tp.totalHelpers) k ||
      dataB (tp.dIx tp.lookupZBase) (4 * tp.numLookups) k) (lookupsT g1 tp.lookupHelpers) wl
    (fun l _ σ => l.length == tp.totalHelpers + tp.numLookups &&
      lookupsB g1 (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase) tp.lookupHelpers l σ)
    (lookupsCode tp) c)
  let c ← sq "TRASH_CHALLENGE_MPTR" 3 c
  let c ← pts "trashcan_walk" "TRASHCAN_COMMS_MPTR_BASE" tp.trashcanBase tp.numTrashcans c
  let c ← sq "Y_MPTR" 4 c
  let c ← pts "quotient_walk" "QUOTIENT_LIMB_COMMS_MPTR_BASE" tp.quotientBase tp.numQuotients c
  let c ← sq "X_MPTR" 5 c
  let (_, c) ← record (step g1 env tp "evals"
    (fun k => trB (1 + tp.numEvals) k || dataB (tp.dIx tp.reversedEvalsMptr) tp.numEvals k)
    (timesT scalarT tp.numEvals) (1 + tp.numEvals) (fun l _ σ => l.length == tp.numEvals &&
      wordsB (tp.dIx tp.reversedEvalsMptr) l σ) (evalsCode tp) c)
  let c ← sq "X1_MPTR" 6 c
  let c ← sq "X2_MPTR" 7 c
  let c ← pt "F_COM_MPTR" tp.fComMptr c
  let (_, c) ← record (step g1 env tp "x3" (fun k => trB 1 k || dataB (tp.chIdx 8) 1 k)
    (squeezeT keccak256) 1 (fun a _ σ => σ (.mem .data (tp.chIdx 8)) ==
      wd (cutX3 tp.truncatedChallenges a)) (x3Code tp) c)
  let (_, c) ← record (step g1 env tp "qEvals"
    (fun k => trB (1 + tp.numPointSets) k || dataB (tp.dIx tp.qEvalCptrMptr) 1 k)
    (timesT scalarT tp.numPointSets) (1 + tp.numPointSets)
    (fun l s σ => l.length == tp.numPointSets && qEvalsB env tp
      (tp.numInstanceCptr - (encodeContractProof g1 s.rest).size - 32 * tp.numPointSets) l σ)
    (qEvalsCode tp) c)
  let c ← sq "X4_MPTR" 9 c
  let c ← pt "PI_MPTR" tp.piMptr c
  let closed : Bool := match semL (ctxOf tp) env (.ordinary fun _ _ => none) (closeCode tp)
      c.V c.σ with
    | .next V' σ' => V' == c.V && ks.all fun k => σ' k == c.σ k
    | _ => false
  record ([("close", c.s.rest.isEmpty && closed)], some ())

end Run

/-- The parts' checks. -/
def partChecks {G : Type} [One G] (g1 : G1Codec G) (env : ExecEnv) (tp : TranscriptPlan)
    (digest : Fr r) (inst : Array (Fr r)) (ms : List (Msg (Fr r) G)) : List Check :=
  let (end', l) := ((parts g1 env tp digest inst ms).run).run []
  l ++ [("every part ran", end'.isSome)]

/-- **The whole section** (`transcript_refines`), and its three large parts. -/
def whole {G : Type} [One G] (g1 : G1Codec G) (env : ExecEnv) (p : Plan) (digest : Fr r)
    (inst : Array (Fr r)) (ms : List (Msg (Fr r) G)) : List Check :=
  let tp := p.transcript
  let m := p.layout
  let P := p.protocol
  let σ₀ := junk.set (.mem .vk 0) (wd digest)
  let V₀ : Vars := [("success", 1), ("r", rW), ("vk", 0x1234)]
  let ks := watched tp
  let one : List Check :=
    match transcriptT g1 keccak256 p digest inst ms, semL (ctxOf tp) env
        (.ordinary fun _ _ => none) (toACodeL (transcriptPC tp)) V₀ σ₀ with
    | some rd, .next V σ =>
        let T := tables ks σ
        let σ := ofTables T σ
        repReadsB g1 env p m rd σ ++
        [("transcript: flags", look V "success" == some 1 && look V "r" == some rW),
         ("transcript: frame", ks.all fun k => transcriptWB tp m k || σ k == σ₀ k)]
    | _, _ => [("transcript: a value and a normal end", false)]
  let large : OptionT (StateM (List Check)) Unit := do
    let some ((), s) := (headT g1 digest inst).run ⟨Bytes.empty, ms⟩ | failure
    let .next V σ := semL (ctxOf tp) env (.ordinary fun _ _ => none) (headCode tp) V₀ σ₀
      | failure
    let T := tables ks σ
    let (t, c) ← record (step g1 env tp "trace" (traceWB tp) (traceT g1 keccak256 P) 1
      (fun a _ σ => traceB g1 tp a σ) (traceCode tp) ⟨s, 6 + tp.numInstances, V, ofTables T σ⟩)
    let (a, c) ← record (step g1 env tp "algebra" (algebraWB tp) (algebraT g1 keccak256 P t)
      (1 + tp.numEvals) (fun a _ σ => bodyB g1 tp a σ) (algebraCode tp) c)
    let (_, c) ← record (step g1 env tp "open" (openWB tp)
      (openT g1 keccak256 p.input.render.truncatedChallenges p.sets.length) 5
      (fun b s σ => s.rest.isEmpty && openB g1 env tp b σ) (openCode tp) c)
    record ([("body after open", bodyB g1 tp a c.σ)], some ())
  let (end', l) := large.run.run []
  let cd := env.calldata
  let enc := encodeContractProof g1 ms
  one ++ l ++ [("the large parts ran", end'.isSome),
    ("calldata: size", cd.length == m.instanceCptr + 32 * p.ni),
    ("calldata: proof length", enc.size == m.proofLen),
    ("calldata: proof", (cd.drop Gen.proofCptr).take enc.size == enc.data.toList),
    ("calldata: public inputs", allB p.ni fun j =>
      wordFrom cd (m.instanceCptr + 32 * j) == wd (inst.getD j 0)),
    ("the messages have the plan's kinds", ms.map Msg.slot == planKinds p),
    ("PhasesFit", P.advicePhases.length == P.challengePhases.length)]

/-! ### Inputs -/

/-- Pseudo-random field element number `i`. -/
def rnd (i : ℕ) : Fr r := frOfDigest (keccak256 (natToBytesBE i 32))

/-- Pseudo-random messages of the given kinds over the toy group; every seventh point is the
    identity and every fifth scalar is 0 or `r - 1`. -/
def randomMsgs (seed : ℕ) (K : List WireSlot) : List (Msg (Fr r) Toy) :=
  K.zipIdx.map fun (k, i) => match k with
    | .g1 => .g1 (if i % 7 = 3 then 1 else .ofAdd (rnd (seed * 1000000 + i)))
    | .fr => .fr (if i % 5 = 1 then 0 else if i % 5 = 2 then -1 else rnd (seed * 1000000 + i))

/-- The messages of proof bytes with the given kinds, over the real curve. -/
def messagesOf : List WireSlot → Bytes → ℕ → Option (List (Msg (Fr r) Instances.G1Affine))
  | [], b, i => if i = b.size then some [] else none
  | .g1 :: K, b, i => do
      let P ← Instances.g1AffineCodec.ofCompressed? (← bytesTake b i 48)
      return .g1 P :: (← messagesOf K b (i + 48))
  | .fr :: K, b, i => do
      let a ← frOfRepr? (← bytesTake b i 32)
      return .fr a :: (← messagesOf K b (i + 32))

/-- Both tests for a plan, on pseudo-random messages. -/
def toyRun (p : Plan) (digest : Fr r) : List Check :=
  let inst : Array (Fr r) := (Array.range p.ni).map fun i =>
    if i % 4 = 1 then 0 else if i % 4 = 2 then -1 else rnd (77 + i)
  let ms := randomMsgs 2 (planKinds p)
  let env := envOf (calldataOf toyCodec ms (inst.toList.map frWord))
  whole toyCodec env p digest inst ms ++ partChecks toyCodec env p.transcript digest inst ms

/-- **Shapes that no recorded circuit has**: the lists of the protocol replaced. -/
def corners (p : Plan) (digest : Fr r) : List (String × List Check) :=
  let P := p.protocol
  let v (name : String) (P : ProtocolPlan) (n : ℕ) (cut : Bool) : String × List Check :=
    let p : Plan := { p with
      protocol := P
      sets := (List.range n).map fun _ => ⟨[0], [none]⟩
      input := { p.input with render := { p.input.render with truncatedChallenges := cut } } }
    (name, toyRun p digest)
  let phases (a c : List (List ℕ)) : ProtocolPlan :=
    { P with advicePhases := a, challengePhases := c }
  let none' : ProtocolPlan :=
    { P with
      advicePhases := []
      challengePhases := []
      helpers := []
      permSets := 0
      permColumns := 0
      trash := 0
      limbs := 1
      instanceQueries := []
      adviceQueries := []
      fixedQueries := [] }
  [v "nothing but one limb" none' 1 true,
   v "no limb, no point set" { P with limbs := 0 } 0 false,
   v "lookups without helpers" { P with helpers := [0, 2, 0] } 3 true,
   v "a phase without challenges first" (phases [[0, 1], [2], [], [3, 4]] [[], [0, 1], [2], []])
     2 false,
   v "no advice in the first phase" (phases [[], [0, 1, 2]] [[0], [1]]) 5 true]

/-- Print the failures of a list of checks; how many there are. -/
def report (name : String) (cs : List Check) : IO ℕ := do
  let wrong := cs.filter (!·.2)
  IO.println s!"{name}: {cs.length} checks{
    if wrong.isEmpty then " hold" else s!": FAIL {wrong.map (·.1)}"}"
  return wrong.length

end Midfall.Corpus.TranscriptWords

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Conformance Midfall.Corpus
open Midfall.Corpus.TranscriptWords Midfall.Proofs.Algebra.Stages Midfall.Assumptions in
/-- See the module docstring. -/
def Midfall.Corpus.TranscriptWords.main (args : List String) : IO UInt32 := do
  let root :: bundles := args
    | IO.eprintln "usage: TranscriptWords <corpus/pin-outputs> <bundle of poseidon> …"; return 2
  let mut bad := 0
  let mut done : List String := []
  let mut poseidon : Option Midfall.Gen.Plan := none
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "Halo2Verifier.sol").pathExists do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
        match Midfall.Gen.Plan.of c.input ⟨0, 0, 0, 0, 0⟩ with
        | .error e => IO.println s!"{c.name}: no plan, {repr e}"
        | .ok p =>
            done := c.name :: done
            bad := bad + (← TranscriptWords.report c.name (toyRun p c.input.vk.transcriptRepr))
            if c.name == "poseidon" then
              poseidon := some p
              for (n, l) in corners p c.input.vk.transcriptRepr do
                bad := bad + (← TranscriptWords.report s!"  {n}" l)
  for b in bundles do
    let js (n : String) := do return jParse (← IO.FS.readFile (System.FilePath.mk b / n))
    let inst ← js "instances.json"
    let proof ← IO.FS.readBinFile (System.FilePath.mk b / "proof.bin")
    let cd ← IO.FS.readBinFile (System.FilePath.mk b / "calldata.bin")
    let res : Except String (List TranscriptWords.Check) := do
      let some p := poseidon | .error "no plan"
      let (_, cols) ← parseInstances (← inst)
      let some col := cols[0]? | .error "no public column"
      let pub : Array (Fr r) := col.map fun b => ((bytesToNatBE b : ℕ) : Fr r)
      let some ms := TranscriptWords.messagesOf (planKinds p) proof 0 | .error "the messages"
      let c := Instances.g1AffineCodec
      letI : One Instances.G1Affine := ⟨⟨true, 0, 0⟩⟩
      let env := TranscriptWords.envOf cd
      let digest := p.input.vk.transcriptRepr
      return ("the recorded calldata is the encoding", cd ==
          calldataOf c ms (pub.toList.map frWord)) ::
        whole c env p digest pub ms ++ partChecks c env p.transcript digest pub ms
    match res with
    | .error e => IO.println s!"{b}: FAIL {e}"; bad := bad + 1
    | .ok l => bad := bad + (← TranscriptWords.report b l)
  bad := bad + (← missing root [] done (·.planned))
  IO.println s!"{done.length} circuits and {bundles.length} proofs, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1
