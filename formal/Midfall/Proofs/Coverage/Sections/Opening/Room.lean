import Midfall.Proofs.Coverage.Sections.Opening.Kit
import Midfall.Ir.Blocks.Opening.Segment
import Midfall.Gen.Main
import Midfall.Proofs.Grouping.Opening

/-!
# Midfall.Proofs.Coverage.Sections.Opening.Room: the facts about the plan, and addresses as slots

## Purpose
What the multi-open section needs of its record and of the memory map, and what follows for the
addresses in its code: each is the address of the slot it is annotated with. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `OpenRoom m S`: every address of the schedule is in its region.
* `fEvalOf S A`: the plan of the evaluation of `f`, from the schedule.
* `OpenFacts L m M`: **the facts of the section**, the hypothesis of `open_ok`.
* `Sched C m S`: the part of them that speaks of the schedule alone; the sub-blocks use this.

## Main statements
* `Sched.named`, `Sched.evalIn`, `Sched.point`: a named word, an evaluation, a point.
* `Sched.ld_ok`, `Sched.winLd_ok`, `Sched.evalLd_ok`, `Sched.key_ok`: the reads are accepted.

## Proof strategy
Linear arithmetic on natural numbers: an aligned address between two bounds of a region is the
region's base and a number of words.

## Assumptions
None here. `OpenFacts` is proved for every plan by `OpenFacts.of_plan` (`Opening/OfPlan.lean`).

## Not covered
The addresses of other sections.

## References
`Midfall/Ir/Blocks/Opening/Plan.lean`, `Midfall/Gen/MemoryMap.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-! ### Words of two regions -/

/-- The `n` words from the address `a` are words of the region `data`. -/
def InData (m : MainMap) (a n : Nat) : Prop := m.dataBase ≤ a ∧ a % 32 = 0 ∧ a + 32 * n ≤ m.sel

/-- The `n` words from the address `a` are words of the key's payload. -/
def InVk (m : MainMap) (a n : Nat) : Prop := m.vk ≤ a ∧ a % 32 = 0 ∧ a + 32 * n ≤ m.dataBase

/-- A point at the address `a`: four words of the payload or four words of `data`. -/
def IsPoint (m : MainMap) (a : Nat) : Prop := InVk m a 4 ∨ InData m a 4

/-! ### The facts -/

/-- **The room of the section**: every address the schedule names lies in the region the code
    annotates it with, and the scratch of the section ends below the end of memory in use. -/
structure OpenRoom (m : MainMap) (S : OpeningSchedule) : Prop where
  /-- The named words and the windows, with the gaps between them. -/
  theta : InData m S.thetaMptr 220
  /-- The header of the payload. -/
  header : InVk m m.vk 32
  /-- The claimed evaluations. -/
  evals : ∀ P ∈ S.sets, ∀ c ∈ P.coms, ∀ a, EvalRef.proof a ∈ c.evals → InData m a 1
  /-- The opened commitments. -/
  coms : ∀ P ∈ S.sets, ∀ c ∈ P.coms, ∀ a, c.com = .point a → IsPoint m a
  /-- The commitments of the simple selectors. -/
  selComs : ∀ a ∈ S.selectorComs, IsPoint m a
  /-- The quotient's commitment has a limb, and its limbs are in `data`. -/
  limbs : 0 < S.numQuotients ∧ InData m S.limbMptr (4 * S.numQuotients)
  /-- One selector sum for each simple selector; the section's scratch follows them. -/
  scratch : S.scratch = m.numer ∧ S.selectorComs.length = m.nsel
  /-- The frame of the last multi-scalar multiplication. -/
  msm : m.numer + 160 * S.msmTerms ≤ m.top
  /-- The tables of the loops. -/
  tables : ∀ P ∈ S.sets, P.rolled = true → m.numer + 32 * (S.tab P).length ≤ m.top
  /-- The frame of the pairing inputs. -/
  low : m.low + 32 * 9 ≤ m.vk

/-- **The plan of the evaluation of `f` that goes with a schedule**: the same addresses, and the
    rotations by their numbers. `A` is the address of `scalar_inv`'s frame. -/
def fEvalOf (S : OpeningSchedule) (A : Nat) : FEvalPlan :=
  { dataA := S.challengeMptr
    x2A := S.at' .x2
    x3A := S.at' .x3
    qCptrA := S.at' .qEvalCptr
    rotA := S.at' .rotPoints
    evalsA := S.at' .qEvalSet
    fEvalA := S.at' .fEval
    nRot := S.distinctRots.length
    sets := rotIndices S.distinctRots (S.sets.map (·.rots))
    siA := A }

/-- **Facts about the multi-open's plan.** `sets` is the accepted condition of at most eight point
    sets (`MainMap.table` has eight table names); the others are proved from the plan
    (`OpenFacts.of_plan`). -/
structure _root_.Midfall.Proofs.Coverage.OpenFacts (L : Layout) (m : MainMap) (M : MainPlan) :
    Prop where
  /-- The planner's own test: windows, sizes, alignment of evaluations. -/
  wf : M.opening.wf = true
  /-- At most eight point sets. -/
  sets : M.opening.sets.length ≤ 8
  /-- The layout's fixed tables are the schedule's. -/
  tabs : L.tabs = M.opening.tabs
  /-- Its addresses are the memory map's. -/
  adr : M.opening.lowMptr = m.low ∧ M.opening.vkMptr = m.vk ∧
    M.opening.challengeMptr = m.dataBase ∧ M.opening.selMptr = m.sel
  /-- The evaluation of `f` reads the same region. -/
  fEval : M.fEval.dataA = m.dataBase ∧ M.fEval.sets.length = M.opening.sets.length
  /-- Every address is in its region. -/
  room : OpenRoom m M.opening
  /-- The plan of the evaluation of `f` is the schedule's. -/
  fEvalEq : M.fEval = fEvalOf M.opening m.frame
  /-- The frame of `scalar_inv` is the memory map's. -/
  frame : M.siA = m.frame

/-- **What the sub-blocks use**: the facts about the schedule alone, without the plan of the whole
    block. -/
structure Sched (C : Ctx) (m : MainMap) (S : OpeningSchedule) : Prop where
  /-- The layout is a main block's. -/
  main : IsMain C.L m
  /-- The regions are in order. -/
  ok : m.ok = true
  /-- The planner's test. -/
  wf : S.wf = true
  /-- At most eight point sets. -/
  sets : S.sets.length ≤ 8
  /-- The fixed tables. -/
  tabs : C.L.tabs = S.tabs
  /-- Where the scratch below the payload starts. -/
  lowA : S.lowMptr = m.low
  /-- Where the payload starts. -/
  vkA : S.vkMptr = m.vk
  /-- Where `data` starts. -/
  dataA : S.challengeMptr = m.dataBase
  /-- Where the selector sums start. -/
  selA : S.selMptr = m.sel
  /-- Every address is in its region. -/
  room : OpenRoom m S

/-- The facts about the schedule, taken out of `OpenFacts`. -/
theorem _root_.Midfall.Proofs.Coverage.OpenFacts.sched {C : Ctx} {m : MainMap} {M : MainPlan}
    (h : IsMain C.L m) (hm : m.ok = true) (hO : OpenFacts C.L m M) : Sched C m M.opening :=
  ⟨h, hm, hO.wf, hO.sets, hO.tabs, hO.adr.1, hO.adr.2.1, hO.adr.2.2.1, hO.adr.2.2.2, hO.room⟩

namespace Sched
variable {C : Ctx} {m : MainMap} {S : OpeningSchedule}

/-! ### Addresses as slots -/

/-- An aligned address of `data` is that of the slot the code annotates it with. -/
theorem dataAt (hS : Sched C m S) {a n k : Nat} (h : InData m a n) (hk : k < n) :
    a + 32 * k = C.L.addr .data (dataIx S.challengeMptr a + k) ∧
      dataIx S.challengeMptr a + k < (C.L.region .data).words := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Layout.addr, hS.main.dat, dataIx, hS.dataA]
  omega

/-- The words `k … k+w-1` from an address of `data` are inside the region. -/
theorem dataRange (hS : Sched C m S) {a n k w : Nat} (h : InData m a n) (hk : k + w ≤ n) :
    dataIx S.challengeMptr a + k + w ≤ (C.L.region .data).words := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  obtain ⟨h1, h2, h3⟩ := h
  simp only [hS.main.dat, dataIx, hS.dataA]
  omega

/-- A named word, or a word of a window, is that of its slot. -/
theorem named (hS : Sched C m S) (w : OpeningWord) {k : Nat} (hk : w.entry.2 + k < 220) :
    S.at' w + 32 * k = C.L.addr .data (S.ix w + k) ∧
      S.ix w + k < (C.L.region .data).words := by
  have h := hS.room.theta
  refine hS.dataAt (n := 220 - w.entry.2) ?_ (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  simp only [InData, OpeningSchedule.at']
  omega

/-- The words `k … k+n-1` after a named word are inside the region. -/
theorem namedRange (hS : Sched C m S) (w : OpeningWord) {k n : Nat}
    (hk : w.entry.2 + k + n ≤ 220) : S.ix w + k + n ≤ (C.L.region .data).words := by
  have h := hS.room.theta
  refine hS.dataRange (n := 220 - w.entry.2) ?_ (by omega)
  obtain ⟨h1, h2, h3⟩ := h
  simp only [InData, OpeningSchedule.at']
  omega

/-- A word of the payload's header is that of its slot. -/
theorem key (hS : Sched C m S) {i : Nat} (hi : i < 32) :
    S.vkMptr + 32 * i = C.L.addr .vk i ∧ i < (C.L.region .vk).words := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  obtain ⟨h1, h2, h3⟩ := hS.room.header
  simp only [Layout.addr, hS.main.vk, hS.vkA, true_and]
  omega

/-- **An evaluation's address is a word of `data`**: one of the proof's, or the named word of the
    linearization. -/
theorem evalIn (hS : Sched C m S) {P : OpeningSet} (hP : P ∈ S.sets) {c : OpenedCom}
    (hc : c ∈ P.coms) {e : EvalRef} (he : e ∈ c.evals) : InData m (S.evalAt e) 1 := by
  cases e with
  | proof a => exact hS.room.evals P hP c hc a he
  | linearization =>
      obtain ⟨h1, h2, h3⟩ := hS.room.theta
      simp only [InData, OpeningSchedule.evalAt, OpeningSchedule.at', OpeningWord.entry]
      omega

/-- **A point's four words**, in the region and at the word the code annotates them with
    (`OpeningSchedule.slot`). -/
theorem point (hS : Sched C m S) {a : Nat} (ha : IsPoint m a) {D : DSet} {sel : Bool}
    (hD : DLe C.L (persD C.L sel) D) :
    a = C.L.addr (S.slot a).1 (S.slot a).2 ∧
      (S.slot a).2 + 4 ≤ (C.L.region (S.slot a).1).words ∧
      ∀ k < 4, D.has C.L (S.slot a).1 ((S.slot a).2 + k) = true := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e : S.slot a = (.vk, (a - S.vkMptr) / 32) := by
      unfold OpeningSchedule.slot; rw [ite_eq_left (by rw [hS.dataA]; omega)]
    have hw : (a - S.vkMptr) / 32 + 4 ≤ (C.L.region .vk).words := by
      simp only [hS.main.vk, hS.vkA]; omega
    rw [e]
    refine ⟨?_, hw, fun k hk => hD _ _ (persD_vk hS.main hS.ok sel (by omega))⟩
    simp only [Layout.addr, hS.main.vk, hS.vkA]; omega
  · have e : S.slot a = (.data, dataIx S.challengeMptr a) := by
      unfold OpeningSchedule.slot; rw [ite_eq_right (by rw [hS.dataA]; omega)]
    have hw := hS.dataRange (k := 0) (w := 4) ⟨h1, h2, h3⟩ (by omega)
    have h0 := hS.dataAt (k := 0) ⟨h1, h2, h3⟩ (by omega)
    rw [e]
    refine ⟨?_, hw, fun k hk => hD _ _ (persD_data hS.main hS.ok sel (by omega))⟩
    simpa using h0.1

/-! ### Reads and writes of the code -/

variable {fs : Option (List String)}

/-- The address `add(NAME, 32 k)` is known. -/
theorem winA_ok (hS : Sched C m S) (w : OpeningWord) {k : Nat} (hk : w.entry.2 + k < 220)
    (K : List (String × U256)) : (S.winA w k).toAExpr.stat K =
      some (BitVec.ofNat 256 (C.L.addr .data (S.ix w + k))) := by
  rw [← (hS.named w hk).1]
  exact stat_add _ _ _

/-- The address `NAME` is known. -/
theorem adr_ok (hS : Sched C m S) (w : OpeningWord) (hk : w.entry.2 < 220)
    (K : List (String × U256)) : (S.adr w).toAExpr.stat K =
      some (BitVec.ofNat 256 (C.L.addr .data (S.ix w))) := by
  have := (hS.named w (k := 0) hk).1
  simp only [Nat.mul_zero, Nat.add_zero] at this
  rw [← this]; rfl

/-- `mload(NAME)` is accepted wherever `persD` holds. -/
theorem ld_ok (hS : Sched C m S) (w : OpeningWord) (hk : w.entry.2 < 220) {T : SState} {sel : Bool}
    (hD : DLe C.L (persD C.L sel) T.D) : (S.ld w).toAExpr.ok C.L T = true :=
  ok_data hS.main hS.ok hD rfl (hS.adr_ok w hk _) (hS.named w (k := 0) hk).2

/-- `mload(add(NAME, 32 k))` is accepted wherever `persD` holds. -/
theorem winLd_ok (hS : Sched C m S) (w : OpeningWord) {k : Nat} (hk : w.entry.2 + k < 220)
    {T : SState} {sel : Bool} (hD : DLe C.L (persD C.L sel) T.D) :
    (S.winLd w k).toAExpr.ok C.L T = true :=
  ok_data hS.main hS.ok hD rfl (hS.winA_ok w hk _) (hS.named w hk).2

/-- The read of an evaluation is accepted wherever `persD` holds. -/
theorem evalLd_ok (hS : Sched C m S) {P : OpeningSet} (hP : P ∈ S.sets) {c : OpenedCom}
    (hc : c ∈ P.coms) {e : EvalRef} (he : e ∈ c.evals) {T : SState} {sel : Bool}
    (hD : DLe C.L (persD C.L sel) T.D) : (S.evalLd e).toAExpr.ok C.L T = true := by
  have h := hS.dataAt (k := 0) (hS.evalIn hP hc he) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at h
  refine ok_data hS.main hS.ok hD ?_ ?_ h.2
  · cases e <;> rfl
  · rw [← h.1]; cases e <;> rfl

/-- `mload(NAME)` of a word of the key's header is accepted wherever `persD` holds. -/
theorem key_ok (hS : Sched C m S) {name : String} {i : Nat} (hi : i < 32) {T : SState} {sel : Bool}
    (hD : DLe C.L (persD C.L sel) T.D) :
    (PExpr.load (S.keyAdr name i) .vk i).toAExpr.ok C.L T = true :=
  ok_vk hS.main hS.ok hD rfl (by rw [← (hS.key hi).1]; rfl) (hS.key hi).2

/-- `mstore(add(NAME, 32 k), e)` keeps the bound. -/
theorem winSt (hS : Sched C m S) (w : OpeningWord) {k : Nat} (hk : w.entry.2 + k < 220)
    {ns : List String} {K : List (String × U256)} {sel cl : Bool} {F : List String} {e : PExpr}
    (he : e.toAExpr.ok C.L { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } = true)
      :
    Acc1 C fs { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F }
      (S.winSt w k e).toACode
      { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } :=
  storeData hS.main hS.ok rfl (hS.winA_ok w hk _) (hS.named w hk).2 he

/-- `mstore(NAME, e)` keeps the bound. -/
theorem adrSt (hS : Sched C m S) (w : OpeningWord) (hk : w.entry.2 < 220)
    {ns : List String} {K : List (String × U256)} {sel cl : Bool} {F : List String} {e : PExpr}
    (he : e.toAExpr.ok C.L { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } = true)
      :
    Acc1 C fs { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F }
      (PCode.store (S.adr w) .data (S.ix w) e).toACode
      { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } :=
  storeData hS.main hS.ok rfl (hS.adr_ok w hk _) (hS.named w (k := 0) hk).2 he

end Sched

end Midfall.Proofs.Coverage.Open
