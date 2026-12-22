import Midfall.Gen.Main
import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Algebra.Stages.Opening
import Midfall.Proofs.Algebra.Stages.TranscriptRel

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRel: the store at the cuts of the opening section

## Purpose
The relations between typed values and the store with which the theorems about the code of the
opening section, of the batching and of the pairing are stated (groups W6, W7 and WV of
docs/STAGES.md, `Stages/Opening/`), the sets of slots that each sub-block writes, and the pieces of
code themselves, cut from the builders of `Midfall/Ir/Blocks/`. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `OpenArg`: the typed input of the section: the reads, the quotient's results, the two factors of
  the linearization.
* `RepOpenKey`, `RepOpenIn`: **the entry of the section**. `RepPair`: **its end**.
* `EvalsAt`, `ComsAt`: every evaluation and every commitment is where the schedule reads it.
* `RepRots`, `RepX1`, `RepSetEvals`, `RepFEval`, `RepFinal`: what the sub-blocks leave.
* `msmPairsT`: the pairs of the last multiplication, in the order of its frame.
* `OpenShape`: what the planner guarantees to the section.
* `rotationsC`, …, `openingC`, `batchC`, `verdictC`: the code, decorations dropped.
* `rotationsW`, …, `openingW`, `batchW`: the slots written.

## Main statements
* `openingC_eq`: the section is one block with the sub-blocks in order.
* `finalPairing_split`: `finalPairingPC` is the batching, then the test and the pairing call.
* `RepKey.forOpening`: the relation of the key (EarlyRel.lean) gives the part read here.
* `openIx_word`: a named word is at a fixed distance from the first challenge.
* `OpenShape.windows`: the sizes of the three tables. `evalOff_succ`, `evalOff_mono`,
  `evalOff_add_le`: the evaluations of the sets are one after the other.

## Proof strategy
Unfolding; everything is `rfl` or a `simp` over the list of sub-blocks.

## Assumptions
None.

## Not covered
The theorems about the code: `Stages/Opening/`. The variables are never described: no sub-block
leaves one (`RefinesIn`, Scope.lean).

## References
`Midfall/Ir/Blocks/Opening/*.lean`, `Midfall/Ir/Blocks/Pairing.lean` (the code);
`Midfall/Gen/Plan/ProofLayout.lean` (`comRef`, `evalRef`); docs/STAGES.md §2 and §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Store Slot RegionName ACode OpeningWord OpeningSet OpeningSchedule ComRef EvalRef
  dataIx lowIx toACodeL evalTab)
open Midfall.Gen (Plan ProtocolPlan PointSet ThetaSlot VkSlot QuotientCode comRef evalRef g1Bytes)

/-! ### The typed input -/

/-- **What the opening section computes from**: the values of the proof, what the quotient block
    left, and the two factors of the linearization, `(x^(n-1), 1 - x^n)`. It is the part of the
    typed state `St5` (Chain.lean) that the section reads. -/
abbrev OpenArg (G : Type) : Type := Reads (Fr r) G × Quot (Fr r) × (Fr r × Fr r)

/-! ### Slots -/

/-- `n` words of `data` from the named word `w` on. -/
def dataW (p : Plan) (w : OpeningWord) (n : ℕ) (k : Slot) : Prop :=
  ∃ i < n, k = .mem "data" (p.opening.ix w + i)

/-- `n` words of the region `reg` from word `b` on. -/
def regionW (reg : RegionName) (b n : ℕ) (k : Slot) : Prop := ∃ i < n, k = .mem reg (b + i)

/-- **The word of `data` of a named word of the opening**: the challenges of the user phases, then
    the table of `OpeningWord.entry`. Used for every question of overlap, and where a relation of
    TranscriptRel.lean or EarlyRel.lean meets the code of this section (`slotIx_word`). -/
theorem openIx_word (p : Plan) (w : OpeningWord) :
    p.opening.ix w = p.layout.userChallenges + w.entry.2 := datIx_theta p w.entry.2

/-! ### The entry -/

section Entry
variable {G : Type}

/-- **What the section reads of the key**: `ω`, `ω⁻¹`, the generator, and the commitments of the
    fixed and of the permutation's columns. A part of `RepKey` (`RepKey.forOpening`). -/
structure RepOpenKey [One G] (g1 : G1Codec G) (p : Plan) (vk : VerifyingKey (Fr r) G) (g : G)
    (σ : Store) : Prop where
  /-- The root of unity. -/
  omega : σ (.mem "vk" (VkSlot.word .omega)) = wd vk.domain.omega
  /-- Its inverse. -/
  omegaInv : σ (.mem "vk" (VkSlot.word .omegaInv)) = wd vk.domain.omegaInv
  /-- The generator. -/
  g1Base : RepPt g1 "vk" (VkSlot.word .g1) g σ
  /-- The commitments of the fixed columns. -/
  fixed : ∀ i < p.protocol.fixedColumns,
    RepPt g1 "vk" (vkIx p (p.fixedCom i)) (vk.fixedCommitments.getD i 1) σ
  /-- The commitments of the permutation's columns. -/
  perm : ∀ i < p.protocol.permColumns,
    RepPt g1 "vk" (vkIx p (p.layout.permCommsBase p.protocol.permColumns + g1Bytes * i))
      (vk.permutation.commitments.getD i 1) σ

/-- **The entry of the opening section**, for the typed input `a`.

    In words: everything the transcript left (`RepReads`), the part of the key above, the value at
    `QUOTIENT_EVAL_MPTR`, one bucket for each simple selector from `SELECTOR_ACC_MPTR` on, and the
    two words at `QUOTIENT_MPTR`. The last field is not about the store: the typed reads have one
    evaluation at `x3` for each point set.

    Not said: that a commitment is in the group. It is, by its type: a calldata with another point
    is not the encoding of typed values (`garbage`, `Stages/Garbage/Accepted.lean`). -/
structure RepOpenIn [One G] (g1 : G1Codec G) (env : ExecEnv) (p : Plan)
    (vk : VerifyingKey (Fr r) G) (g : G) (a : OpenArg G) (σ : Store) : Prop where
  /-- What the transcript left. -/
  reads : RepReads g1 env p a.1 σ
  /-- The key. -/
  key : RepOpenKey g1 p vk g σ
  /-- `QUOTIENT_EVAL_MPTR`: the value of the linearized polynomial. -/
  quotEval : σ (.mem "data" (slotIx p .quotientEval)) = wd a.2.1.eval
  /-- `SELECTOR_ACC_MPTR`: the buckets. -/
  buckets : ∀ j < p.protocol.selectors.length, σ (.mem "sel" j) = wd (a.2.1.buckets.getD j 0)
  /-- `QUOTIENT_MPTR`: the step from limb to limb, `x^(n-1)`. -/
  split : σ (.mem "data" (slotIx p .quotient)) = wd a.2.2.1
  /-- The word after it: `1 - x^n`. -/
  oneMinus : σ (.mem "data" (slotIx p .quotient + 1)) = wd a.2.2.2
  /-- One evaluation at `x3` for each point set. -/
  qEvalsLength : a.1.qEvals.length = p.sets.length

/-- **The relation of the key gives the part that the section reads.** Hypotheses: the key has as
    many commitments as the plan counts (`PlanError.keyShape "fixed commitments"`; for the
    permutation `PlanError.countsAgree`), so the default of `getD` is never used. -/
theorem RepKey.forOpening {G₂ : Type} [One G] [Inv G₂] {g1 : G1Codec G} {c₂ : G2Enc G₂} {g : G}
    {params : ParamsVerifierKZG G G₂} {p : Plan} {vk : VerifyingKey (Fr r) G} {c : QuotientCode}
    {σ : Store} (h : RepKey g1 c₂ g params p vk c σ)
    (hf : vk.fixedCommitments.size = p.protocol.fixedColumns)
    (hs : vk.permutation.commitments.size = p.protocol.permColumns) : RepOpenKey g1 p vk g σ where
  omega := h.omega
  omegaInv := h.omegaInv
  g1Base := h.g1Base
  fixed i hi := by
    have e : vk.fixedCommitments.getD i 1 = vk.fixedCommitments.getD i g := by
      simp [Array.getD, hf, hi]
    rw [e]; exact h.fixed i hi
  perm i hi := by
    have e : vk.permutation.commitments.getD i 1 = vk.permutation.commitments.getD i g := by
      simp [Array.getD, hs, hi]
    rw [e]; exact h.perm i hi

end Entry

/-! ### Where the schedule reads evaluations and commitments -/

section Sources
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-- **Every evaluation that the schedule reads is there**: for each polynomial of each point set, at
    each rotation of the set, the word at the address of `evalRef` is that of the value `evalT`. -/
def EvalsAt (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (σ : Store) : Prop :=
  ∀ S ∈ p.sets, ∀ c ∈ S.coms, ∀ rot ∈ S.rots,
    σ (.mem "data" (dataIx p.opening.challengeMptr
      (p.opening.evalAt (evalRef p.addresses p.protocol c rot)))) = wd (evalT p rd q c rot)

/-- **Every point that the last multiplication reads is there**: the commitments of the point sets
    at the addresses of `comRef`, the limbs of the quotient, the commitments of the simple
    selectors, and `f_com`. -/
structure ComsAt (g1 : G1Codec G) (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G)
    (σ : Store) : Prop where
  /-- The commitments with an address of their own. A committed instance column has none; the
      linearized polynomial is not one of them. -/
  named : ∀ S ∈ p.sets, ∀ s, some s ∈ S.coms → ∀ ad,
    comRef p.addresses p.protocol (some s) = .point ad →
      RepPt g1 (p.opening.slot ad).1 (p.opening.slot ad).2 (comT p vk a.1 a.2.1 a.2.2 (some s)) σ
  /-- The limbs. -/
  limbs : ∀ j < p.protocol.limbs,
    RepPt g1 (p.opening.slot (p.opening.limbMptr + 128 * j)).1
      (p.opening.slot (p.opening.limbMptr + 128 * j)).2 (a.1.ptNamed p.protocol (.limb j)) σ
  /-- The simple selectors. -/
  selectors : ∀ c ∈ p.protocol.selectors,
    RepPt g1 (p.opening.slot (p.fixedCom c)).1 (p.opening.slot (p.fixedCom c)).2
      (vk.fixedCommitments.getD c 1) σ
  /-- `F_COM_MPTR`. -/
  fCom : RepPt g1 "data" (p.opening.ix .fCom) (a.1.ptNamed p.protocol .fCom) σ

end Sources

/-! ### What the sub-blocks leave -/

section Cuts
variable {G : Type}

/-- **The rotation points** (sub-block 1): word `k` of `ROT_POINTS_MPTR` is the opening point of the
    `k`-th distinct rotation, in increasing order. -/
def RepRots (p : Plan) (vk : VerifyingKey (Fr r) G) (x : Fr r) (σ : Store) : Prop :=
  ∀ k < p.opening.distinctRots.length, σ (.mem "data" (p.opening.ix .rotPoints + k)) =
    wd (rotPoint vk x (p.opening.distinctRots.getD k 0))

/-- **The powers of `x1`** (sub-block 2): word `i` of `X1_POWERS_MPTR` is `x1^i`, or its low 128
    bits when challenges are truncated. -/
def RepX1 (p : Plan) (x1 : Fr r) (σ : Store) : Prop :=
  ∀ i < p.opening.x1Count, σ (.mem "data" (p.opening.ix .x1Powers + i)) = wd (powT (cutT p) x1 i)

/-- **The batched evaluations of one point set**, number `s`: the values `v`, in the order of the
    set's rotations, after those of the sets before it. -/
def RepSetEval (p : Plan) (s : ℕ) (v : List (Fr r)) (σ : Store) : Prop :=
  ∀ k < v.length, σ (.mem "data" (p.opening.ix .qEvalSet + p.opening.evalOff s + k)) =
    wd (v.getD k 0)

/-- **The batched evaluations of all point sets** (sub-blocks 3): from `Q_EVAL_SET_MPTR` on, set
    after set. -/
def RepSetEvals (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (σ : Store) : Prop :=
  ∀ s S, p.sets[s]? = some S → RepSetEval p s (setEvalT p rd q S) σ

/-- **`f_eval`** (sub-block 4), at `F_EVAL_MPTR`. -/
def RepFEval (p : Plan) (fe : Fr r) (σ : Store) : Prop :=
  σ (.mem "data" (p.opening.ix .fEval)) = wd fe

/-- **The final commitment and the final value** (sub-block 5): the point at `FINAL_COM_MPTR` and
    the word at `V_MPTR`. -/
def RepFinal (g1 : G1Codec G) (p : Plan) (b : G × Fr r) (σ : Store) : Prop :=
  RepPt g1 "data" (p.opening.ix .finalCom) b.1 σ ∧ σ (.mem "data" (p.opening.ix .v)) = wd b.2

/-- **The two points of the pairing** (sub-block 6, and again after the batching): `lhs` at
    `PAIRING_LHS_MPTR`, `rhs` at `PAIRING_RHS_MPTR`, four words each. -/
def RepPair (g1 : G1Codec G) (p : Plan) (k : PairIn G) (σ : Store) : Prop :=
  RepPt g1 "data" (p.opening.ix .pairingLhs) k.lhs σ ∧
    RepPt g1 "data" (p.opening.ix .pairingRhs) k.rhs σ

/-- **What the evaluation of `f` reads**: the challenges, the rotation points, the batched
    evaluations, and the evaluations at `x3`, which are in the calldata. -/
structure RepFEvalIn (env : ExecEnv) (p : Plan) (vk : VerifyingKey (Fr r) G)
    (a : Reads (Fr r) G × Quot (Fr r)) (σ : Store) : Prop where
  /-- `X2_MPTR`. -/
  x2 : σ (.mem "data" (p.opening.ix .x2)) = wd a.1.x2
  /-- `X3_MPTR`. -/
  x3 : σ (.mem "data" (p.opening.ix .x3)) = wd a.1.x3
  /-- `Q_EVAL_CPTR_MPTR`. -/
  qCptr : σ (.mem "data" (p.opening.ix .qEvalCptr)) = BitVec.ofNat 256 p.layout.qEvalsCptr
  /-- The evaluations at `x3`. -/
  qEvals : ∀ i < p.sets.length,
    wordFrom env.calldata (p.layout.qEvalsCptr + 32 * i) = wd (a.1.qEvals.getD i 0)
  /-- There is one for each point set. -/
  length : a.1.qEvals.length = p.sets.length
  /-- The rotation points. -/
  rots : RepRots p vk a.1.x σ
  /-- The batched evaluations. -/
  evals : RepSetEvals p a.1 a.2 σ

/-- **What the last multiplication reads**, for the section's input and `f_eval`. -/
structure RepMsmIn [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
    (g1 : G1Codec G) (env : ExecEnv) (p : Plan) (vk : VerifyingKey (Fr r) G)
    (a : OpenArg G × Fr r) (σ : Store) : Prop where
  /-- `X4_MPTR`. -/
  x4 : σ (.mem "data" (p.opening.ix .x4)) = wd a.1.1.x4
  /-- `Q_EVAL_CPTR_MPTR`. -/
  qCptr : σ (.mem "data" (p.opening.ix .qEvalCptr)) = BitVec.ofNat 256 p.layout.qEvalsCptr
  /-- The evaluations at `x3`, in the calldata. -/
  qEvals : ∀ i < p.sets.length,
    wordFrom env.calldata (p.layout.qEvalsCptr + 32 * i) = wd (a.1.1.qEvals.getD i 0)
  /-- `F_EVAL_MPTR`. -/
  fEval : RepFEval p a.2 σ
  /-- `QUOTIENT_MPTR`. -/
  split : σ (.mem "data" (p.opening.ix .quotient)) = wd a.1.2.2.1
  /-- The word after it. -/
  oneMinus : σ (.mem "data" (p.opening.ix .quotient + 1)) = wd a.1.2.2.2
  /-- The powers of `x1`. -/
  x1 : RepX1 p a.1.1.x1 σ
  /-- The buckets. -/
  buckets : ∀ j < p.protocol.selectors.length, σ (.mem "sel" j) = wd (a.1.2.1.buckets.getD j 0)
  /-- The points. -/
  coms : ComsAt g1 p vk a.1 σ

/-- **What the last sub-block reads**: `b = ((final_com, v), (π, x3))` and the generator `g`. -/
structure RepPairIn (g1 : G1Codec G) (p : Plan) (g : G) (b : (G × Fr r) × (G × Fr r)) (σ : Store) :
    Prop where
  /-- `FINAL_COM_MPTR`, `V_MPTR`. -/
  final : RepFinal g1 p b.1 σ
  /-- `PI_MPTR`. -/
  pi : RepPt g1 "data" (p.opening.ix .pi) b.2.1 σ
  /-- `X3_MPTR`. -/
  x3 : σ (.mem "data" (p.opening.ix .x3)) = wd b.2.2
  /-- The generator, in the key. -/
  g1Base : RepPt g1 "vk" (VkSlot.word .g1) g σ

end Cuts

/-! ### The pairs of the last multiplication -/

section Pairs
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G)

/-- **The pairs of one commitment** with the scalar `sc`: itself, no pair for a committed instance
    column (the point at infinity), and for the linearized polynomial one pair for each limb and
    one for each simple selector (`comPairsPC`). -/
def comPairsT (sc : Fr r) : Option CommitSlot → List (G × Fr r)
  | none =>
      ((List.range p.protocol.limbs).map fun j =>
        (a.1.ptNamed p.protocol (.limb j), sc * (a.2.2.2 * a.2.2.1 ^ j))) ++
      p.protocol.selectors.zipIdx.map fun (c, j) =>
        (vk.fixedCommitments.getD c 1, sc * a.2.1.buckets.getD j 0)
  | some (.instance_ _ _) => []
  | some (.anon _) => []
  | some s => [(comT p vk a.1 a.2.1 a.2.2 (some s), sc)]

/-- **The pairs of the last multiplication, in the order of the frame** (`finalMsmPC`): the
    commitments of each point set, then `f_com`. -/
def msmPairsT : List (G × Fr r) :=
  (p.sets.zipIdx.flatMap fun (S, s) => S.coms.zipIdx.flatMap fun (c, i) =>
    comPairsT p vk a (powT (cutT p) a.1.x1 i * powT (cutT p) a.1.x4 s) c) ++
    [(a.1.ptNamed p.protocol .fCom, powT (cutT p) a.1.x4 p.sets.length)]

end Pairs

/-! ### What the planner guarantees -/

/-- **The facts about a plan that the theorems on the code need.** None is a new check: each follows
    from `Plan.of I q = .ok p`, most of them by construction (`openShape_of_plan`,
    `Stages/OpeningRef/Shape.lean`). -/
structure OpenShape (p : Plan) : Prop where
  /-- The builders' precondition: there is a point set; no set is empty; the three tables fit in
      their windows (`PlanError.window`). -/
  wf : p.opening.wf = true
  /-- Every opened evaluation is one of the proof. -/
  evals : ∀ S ∈ p.sets, ∀ s, some s ∈ S.coms → ∀ rot ∈ S.rots, (s, rot) ∈ p.protocol.evals
  /-- Every opened commitment is one of the proof or of the key, or is a committed instance
      column. -/
  coms : ∀ S ∈ p.sets, ∀ s, some s ∈ S.coms → match s with
    | .instance_ _ _ => True
    | .anon _ => False
    | .fixed c => c < p.protocol.fixedColumns
    | .sigma i => i < p.protocol.permColumns
    | s => s ∈ p.protocol.commitments
  /-- The simple selectors are fixed columns. -/
  selectors : ∀ c ∈ p.protocol.selectors, c < p.protocol.fixedColumns
  /-- The names of the proof's commitments are different, so each has its own position. -/
  nodup : p.protocol.commitments.Nodup

/-- **The three windows hold their contents**: 28 rotation points, 65 powers, 56 evaluations. -/
theorem OpenShape.windows {p : Plan} (hs : OpenShape p) :
    p.opening.distinctRots.length ≤ 28 ∧ p.opening.x1Count ≤ 65 ∧
      p.opening.evalOff p.opening.sets.length ≤ 56 := by
  have h := hs.wf
  simp only [Midfall.Ir.OpeningSchedule.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- The sums of the sets lie one after the other. -/
theorem evalOff_succ (S : OpeningSchedule) {s : ℕ} {T : OpeningSet} (h : S.sets[s]? = some T) :
    S.evalOff (s + 1) = S.evalOff s + T.rots.length := by
  simp [OpeningSchedule.evalOff, List.take_add_one, h]

/-- An earlier set's sums start earlier. -/
theorem evalOff_mono (S : OpeningSchedule) {s t : ℕ} (h : s ≤ t) : S.evalOff s ≤ S.evalOff t := by
  induction t, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ t _ ih =>
      refine ih.trans ?_
      cases ht : S.sets[t]? with
      | some T => rw [evalOff_succ S ht]; exact Nat.le_add_right _ _
      | none =>
          have := List.getElem?_eq_none_iff.mp ht
          rw [OpeningSchedule.evalOff, OpeningSchedule.evalOff, List.take_of_length_le this,
            List.take_of_length_le (by omega)]

/-- The sums of set `s` lie before those of a later set, and inside the window. -/
theorem evalOff_add_le (S : OpeningSchedule) {s t : ℕ} {T : OpeningSet} (h : S.sets[s]? = some T)
    (hst : s < t) : S.evalOff s + T.rots.length ≤ S.evalOff t :=
  (evalOff_succ S h).symm.le.trans (evalOff_mono S hst)

/-! ### The code -/

section Code
variable (p : Plan)

/-- Sub-block 1: the rotation points. -/
def rotationsC : List ACode := [.block (toACodeL p.opening.rotationsPC)]
/-- Sub-block 2: the powers of `x1`. -/
def x1PowersC : List ACode := [.block (toACodeL p.opening.x1PowersPC)]
/-- The sub-block of the point set `S`, number `s`. -/
def evalSetC (s : ℕ) (S : OpeningSet) : List ACode := [.block (toACodeL (p.opening.evalSetPC s S))]
/-- Sub-blocks 3: the batched evaluations, one block for each point set. -/
def evalSetsC : List ACode := p.opening.sets.zipIdx.flatMap fun (S, s) => evalSetC p s S
/-- Sub-block 4: `f_eval`. `site` is the number of its first precompile call. -/
def fEvalC (site : ℕ) : List ACode := [.block (toACodeL (Midfall.Ir.fEvalBodyPC p.fEval site))]
/-- Sub-block 5: the last multiplication and `v`. -/
def finalMsmC (site : ℕ) : List ACode := [.block (toACodeL (p.opening.finalMsmPC site))]
/-- Sub-block 6: the points of the pairing. -/
def pairingInputsC (site : ℕ) : List ACode := [.block (toACodeL (p.opening.pairingInputsPC site))]

/-- **The opening section** as the main block prints it (`MainPlan.parts`), `site` being
    `MainPlan.openingSite`. -/
def openingC (site : ℕ) : List ACode :=
  [(p.opening.openingPC site p.fEval.sets.length (Midfall.Ir.fEvalBodyPC p.fEval site)).toACode]

/-- **The batching** (`FinalPairing.yul:15-58`): the first statement of `finalPairingPC` with an
    accumulator, nothing without. `site` is `MainPlan.pairingSite`. -/
def batchC (site : ℕ) : List ACode :=
  if p.acc.isSome then [(Midfall.Ir.accBatchPC p.pairing site).toACode] else []

/-- **The test of `success`, the pairing and the return** (`FinalPairing.yul:59-80`,
    `TraceReturn.yul`): the rest of `finalPairingPC`, and `finalPC`. -/
def verdictC (site : ℕ) : List ACode :=
  let S := p.pairing
  let rhs := Midfall.Ir.pairingRhsSlot S.challengeMptr S.thetaMptr
  let lhs := Midfall.Ir.pairingLhsSlot S.challengeMptr S.thetaMptr
  Midfall.Ir.PCode.toACode Midfall.Ir.requireSuccess ::
    (Midfall.Ir.PCode.call false ["success"] "ec_pairing" [Midfall.Ir.pv "success", rhs.e, lhs.e]
      (Midfall.Ir.ecPairingI S rhs.ix lhs.ix (if p.acc.isSome then site + 4 else site))).toACode ::
    toACodeL (Midfall.Ir.finalPC S.lowMptr)

/-- **The section is one block with the sub-blocks in order.** -/
theorem openingC_eq (site : ℕ) : openingC p site =
    [.block (rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++ (fEvalC p site ++
      (finalMsmC p (site + p.fEval.sets.length) ++
        pairingInputsC p (site + p.fEval.sets.length + 1))))))] := by
  -- Every body becomes `.block (toACodeL body)`, whatever its number; then the list is split.
  have h : ∀ (l : List (List Midfall.Ir.PCode)) (n : ℕ),
      toACodeL ((l.zipIdx n).map fun (b, i) => Midfall.Ir.subBlockPC (i + 1) b) =
        l.map fun b => ACode.block (toACodeL b) := by
    intro l
    induction l with
    | nil => intro n; rfl
    | cons b l ih =>
        intro n
        rw [List.zipIdx_cons, List.map_cons, toACodeL, ih]
        rfl
  have hs : ∀ l : List (OpeningSet × ℕ),
      l.flatMap (fun (S, s) => evalSetC p s S) =
        l.map fun (S, s) => ACode.block (toACodeL (p.opening.evalSetPC s S)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ih]; rfl
  unfold openingC evalSetsC Midfall.Ir.OpeningSchedule.openingPC
  rw [Midfall.Ir.PCode.toACode, Midfall.Ir.PCode.toACode, h, hs]
  simp only [Midfall.Ir.OpeningSchedule.openingBodies, List.map_append, List.map_cons,
    List.map_nil, List.map_map, rotationsC, x1PowersC, fEvalC, finalMsmC, pairingInputsC,
    List.cons_append, List.nil_append]
  rfl

/-- **`finalPairingPC` and `finalPC` are the batching, then the verdict.** -/
theorem finalPairing_split (site : ℕ) :
    toACodeL (Midfall.Ir.finalPairingPC p.pairing p.acc.isSome site) ++
      toACodeL (Midfall.Ir.finalPC p.pairing.lowMptr) = batchC p site ++ verdictC p site := by
  unfold batchC verdictC Midfall.Ir.finalPairingPC
  cases p.acc.isSome <;> rfl

end Code

/-! ### The slots written -/

section Writes
variable (p : Plan)

/-- Sub-block 1: one word for each distinct rotation. -/
def rotationsW : Slot → Prop := dataW p .rotPoints p.opening.distinctRots.length

/-- Sub-block 2: one word for each power; the first is always written. -/
def x1PowersW : Slot → Prop := dataW p .x1Powers (max 1 p.opening.x1Count)

/-- The sub-block of one point set: the sums, and the table of addresses of its loop form. -/
def evalSetW (s : ℕ) (S : OpeningSet) (k : Slot) : Prop :=
  regionW "data" (p.opening.ix .qEvalSet + p.opening.evalOff s) S.rots.length k ∨
    S.rolled = true ∧ regionW (evalTab s) 0 S.refs.length k

/-- Sub-blocks 3. -/
def evalSetsW (k : Slot) : Prop := ∃ s S, p.opening.sets[s]? = some S ∧ evalSetW p s S k

/-- Sub-block 4: the result, and the frame of `scalar_inv` (six words, `scalarInvPF`; the region
    `fr` is scratch, no other section reads it). -/
def fEvalW (k : Slot) : Prop := k = .mem "data" (p.opening.ix .fEval) ∨ ∃ i, k = .mem "fr" i

/-- Sub-block 5: the pairs, five words each, the point and the value. -/
def finalMsmW (k : Slot) : Prop :=
  regionW "msm" 0 (5 * p.opening.msmTerms) k ∨ dataW p .finalCom 4 k ∨ dataW p .v 1 k

/-- Sub-block 6: the frame, and the two points. -/
def pairingInputsW (k : Slot) : Prop :=
  regionW "pcs" 0 9 k ∨ dataW p .pairingLhs 4 k ∨ dataW p .pairingRhs 4 k

/-- **The slots that the opening section may change.** -/
def openingW (k : Slot) : Prop :=
  rotationsW p k ∨ x1PowersW p k ∨ evalSetsW p k ∨ fEvalW p k ∨ finalMsmW p k ∨ pairingInputsW p k

/-- **The slots that the batching may change**: its frame of 17 words, and the two points. None
    without an accumulator. -/
def batchW (k : Slot) : Prop :=
  p.acc.isSome = true ∧ (regionW "bat" (lowIx p.layout.low p.layout.pairingBatchStart) 17 k ∨
    dataW p .pairingLhs 4 k ∨ dataW p .pairingRhs 4 k)

end Writes

end Midfall.Proofs.Algebra.Stages
