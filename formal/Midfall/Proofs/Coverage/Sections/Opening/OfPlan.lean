import Midfall.Proofs.Addresses
import Midfall.Proofs.Coverage.Sections.Opening.FEvalBlock
import Midfall.Proofs.Coverage.Sections.Opening.PlanSets
import Midfall.Proofs.Coverage.Sections.Opening.Rolled
import Midfall.Proofs.Lowering.Assemble

/-!
# Midfall.Proofs.Coverage.Sections.Opening.OfPlan: the facts of the multi-open hold for every plan

## Purpose
The proof that the hypothesis of `open_ok` holds for the records that the planner makes: the
schedule passes the planner's own test, and every address is in its region. Layer: coverage
(SPEC §3, §11).

## Main definitions
None.

## Main statements
* `comRef_point`: the address of a commitment is in the payload or in `data`.
* `OpenRoom.of_plan`: every address of the schedule is in its region.
* `OpenFacts.of_plan`: **the facts of the section, for every accepted key.**

## Proof strategy
The planner's tests are read by `checked_of_plan`, and the schedule's own test follows from them
(`Checked.opening_wf`). The addresses: each base is the one before it and a number of words
(`mapBases`), so what is left is linear arithmetic with the bounds of `PlanSets.lean`.

## Assumptions
At most eight point sets (`h8`): the memory map names eight tables. It is the accepted condition
`Supported.opening`.

## Not covered
The other sections' facts.

## References
`Midfall/Gen/Plan/Blocks.lean`, `Midfall/Gen/MemoryMap.lean`; `docs/COVERAGE.md` §4, §5, S9, R3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Ir Midfall.Gen

/-! ### The addresses of a memory map -/

/-- A helper's place among all helpers: `j` after those of the lookups before number `l`. -/
theorem helper_lt : ∀ (ns : List Nat) (l : Nat) {n j : Nat}, ns[l]? = some n → j < n →
    (ns.take l).sum + j < ns.sum
  | [], l, n, j, h, _ => by simp at h
  | a :: ns, 0, n, j, h, hj => by simp at h; simp; omega
  | a :: ns, l + 1, n, j, h, hj => by
      have := helper_lt ns l (by simpa using h) hj
      simp only [List.take_succ_cons, List.sum_cons]; omega

/-- Memory ends after every region of the list of `traceMptr`. -/
theorem le_trace (q : LayoutPlan) : q.quotientTmp + 32 * q.qEvalSourceWords ≤ q.traceMptr ∧
    q.quotientTmp + 160 * q.finalMsmTerms ≤ q.traceMptr := by
  exact ⟨(Lowering.roundUp_max (List.mem_of_getElem? (i := 16) rfl)).1,
    (Lowering.roundUp_max (List.mem_of_getElem? (i := 18) rfl)).1⟩

/-! ### The schedule of a plan -/

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan}

/-- **Where the regions of a plan are**: the key's payload with its header first and its commitments
    last, and `data` from the challenges to the selector sums. `hm`: the regions do not overlap
    (`QuotientOf.map_ok`). -/
theorem places (hm : p.layout.mainMap.ok = true) :
    p.layout.mainMap.vk = p.addresses.vkMptr ∧
    p.layout.mainMap.dataBase = p.addresses.challengeMptr ∧
    p.layout.mainMap.sel = p.addresses.selectorAccMptr ∧
    p.addresses.vkMptr % 32 = 0 ∧ p.addresses.challengeMptr % 32 = 0 ∧
    p.addresses.challengeMptr = p.addresses.vkMptr + 32 * (32 + p.quotient.consts +
      p.quotient.programWords + 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns) := by
  obtain ⟨-, _, _, m1, m2, _⟩ := (MainMap.ok_iff _).mp hm
  exact ⟨rfl, rfl, rfl, m1, m2, rfl⟩

/-- **The address of a commitment that is a point**: in the key's payload for a fixed or a
    permutation column, else in `data`, before the selector sums. -/
theorem comRef_point (h : Checked I q p) (hm : p.layout.mainMap.ok = true)
    {c : Option CommitSlot} (hc : SlotOk p.protocol c) {a : Nat}
    (ha : comRef p.addresses p.protocol c = .point a) : IsPoint p.layout.mainMap a := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mapBases p.addresses
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := places hm
  have hq := h.limbs_pos
  have hg : g1Bytes = 128 := rfl
  have hL : p.addresses.lookupHelpers = p.protocol.helpers := rfl
  have hZ : p.addresses.numPermutationZs = p.protocol.permSets := rfl
  have hT : p.addresses.numTrashcans = p.protocol.trash := rfl
  have hQ : p.addresses.numQuotients = p.protocol.limbs := rfl
  have hA : p.addresses.totalAdvices = p.protocol.advicePhases.flatten.length :=
    List.length_flatten.symm
  rw [hL] at b5 b7 b8
  simp only [IsPoint, InVk, InData, p1, p2, p3]
  match c, hc with
  | none, _ => cases ha
  | some (.instance_ _ _), _ => cases ha
  | some (.anon _), _ => cases ha
  | some (.advice _ c), _ =>
      cases ha
      have : p.protocol.advicePhases.flatten.idxOf c ≤ p.protocol.advicePhases.flatten.length :=
        List.idxOf_le_length
      right; rw [hg]; omega
  | some (.lookupM _ l), hc =>
      cases ha
      have hc : l < p.protocol.helpers.length := hc
      right; rw [hg]; omega
  | some (.permProduct _ i), hc =>
      cases ha
      have hc : i < p.protocol.permSets := hc
      right; rw [hg]; omega
  | some (.lookupHelper _ l j), hc =>
      cases ha
      obtain ⟨n, hn, hj⟩ := hc
      have := helper_lt _ _ hn hj
      right; rw [hg]; omega
  | some (.lookupAcc _ l), hc =>
      cases ha
      have hc : l < p.protocol.helpers.length := hc
      right; rw [hg]; omega
  | some (.trash _ i), hc =>
      cases ha
      have hc : i < p.protocol.trash := hc
      right; rw [hg]; omega
  | some (.fixed c), hc =>
      cases ha
      have hc : c < p.protocol.fixedColumns := hc
      left
      simp only [LayoutPlan.fixedCommsBase, LayoutPlan.permCommsBase, hg]
      omega
  | some (.sigma i), hc =>
      cases ha
      have hc : i < p.protocol.permColumns := hc
      left
      simp only [LayoutPlan.permCommsBase, hg]
      omega

/-- **Every address of the schedule of a plan is in its region.** -/
theorem OpenRoom.of_plan (h : Checked I q p) (hm : p.layout.mainMap.ok = true) :
    OpenRoom p.layout.mainMap p.opening := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := mapBases p.addresses
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := places hm
  have hq := h.limbs_pos
  have hg : g1Bytes = 128 := rfl
  have hQ : p.addresses.numQuotients = p.protocol.limbs := rfl
  have hE : p.addresses.numEvals = p.protocol.evals.length := rfl
  have hin : ∀ P ∈ p.opening.sets, ∀ c ∈ P.coms, ∃ s ∈ p.sets, ∃ c' ∈ s.coms,
      c = { com := comRef p.addresses p.protocol c'
            evals := s.rots.map (evalRef p.addresses p.protocol c') } := by
    intro P hP c hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hP
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact ⟨s, hs, c', hc', rfl⟩
  obtain ⟨t1, t2⟩ := le_trace p.layout
  constructor
  · show InData _ p.addresses.thetaMptr 220
    simp only [InData, p2, p3]; omega
  · simp only [InVk, p1, p2]; omega
  · intro P hP c hc a ha
    obtain ⟨s, -, c', -, rfl⟩ := hin P hP c hc
    obtain ⟨r, -, hr⟩ := List.mem_map.mp ha
    cases c' with
    | none => cases hr
    | some c' =>
        cases hr
        have : p.protocol.evals.idxOf (c', r) ≤ p.protocol.evals.length := List.idxOf_le_length
        simp only [InData, p2, p3]; omega
  · intro P hP c hc a ha
    obtain ⟨s, hs, c', hc', rfl⟩ := hin P hP c hc
    exact comRef_point h hm (h.coms_ok s hs c' hc') ha
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have := h.selectors_lt c hc
    refine Or.inl ?_
    simp only [InVk, p1, p2, Plan.fixedCom, LayoutPlan.fixedCommsBase, LayoutPlan.permCommsBase,
      hg]
    omega
  · refine ⟨hq, ?_⟩
    show InData _ p.addresses.quotientLimbBase (4 * p.protocol.limbs)
    simp only [InData, p2, p3]; omega
  · have : p.opening.selectorComs.length = p.protocol.selectors.length := List.length_map ..
    refine ⟨?_, this⟩
    rw [OpeningSchedule.scratch, this]
    rfl
  · exact t2
  · intro P hP hr
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 32 ?_) _) t1
    refine (le_foldl_max _ 0).2 _ (List.mem_map.mpr ?_)
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hP
    refine ⟨(evalTab s, p.opening.tab P), List.mem_filterMap.mpr ⟨(P, s),
      List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs), by simp [hr]⟩, rfl⟩
  · have : p.addresses.pcsLowEnd ≤ p.addresses.vkMptr :=
      (le_foldl_max _ 0).2 _ (List.mem_of_getElem? (i := 1) rfl)
    have h' : p.addresses.pcsLowEnd = p.addresses.low + 32 * 32 := rfl
    show p.addresses.low + 32 * 9 ≤ p.addresses.vkMptr
    omega

end

/-! ### The facts of a plan -/

/-- **The facts about the multi-open hold for the records of every accepted key.**

    Hypotheses: `hp`, `p` is the plan of an input, for some sizes `q` of the quotient; `h8`, it has
    at most eight point sets, the accepted condition; `hm`, the regions of memory do not overlap
    (`QuotientOf.map_ok`); `ht`, the layout has the tables of the main block, as the last stage
    builds it. -/
theorem _root_.Midfall.Proofs.Coverage.OpenFacts.of_plan {I : GenInput} {q : QuotientSizes}
    {p : Plan} (hp : Plan.of I q = .ok p) (hm : p.layout.mainMap.ok = true)
    (h8 : p.sets.length ≤ 8) (codehash certHash : Nat) (b : QuotientSection) {L : Layout}
    (ht : L.tabs = (p.main codehash certHash b).tabs) :
    OpenFacts L p.layout.mainMap (p.main codehash certHash b) := by
  have h := checked_of_plan hp
  have hlen : p.opening.sets.length = p.sets.length := List.length_map ..
  refine ⟨h.opening_wf, ?_, ht, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, ?_⟩, OpenRoom.of_plan h hm, rfl, rfl⟩
  · exact Nat.le_trans (Nat.le_of_eq hlen) h8
  · show ((p.opening.sets.map (·.rots)).map _).length = _
    rw [List.length_map, List.length_map]
    rfl

end Midfall.Proofs.Coverage.Open
