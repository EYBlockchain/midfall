import Midfall.Proofs.Coverage.Sections.Quotient.PlanWords

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.PlanPerm: a planned permutation record is well formed

## Purpose
The triple of the permutation's body asks for the record's sizes and addresses (`PermWf`). This file
proves them for the record that the planner makes. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `coms_pos`, `coms_ge`: the proof has a commitment, and at least `degree - 1` of them.
* `tmp_top`, `coms_top`: the end of memory is above the quotient's scratch and the commitments.
* `stack_top`: the interpreter's stack has at least six words.
* `last_mem`: **the proof has the last-row evaluation of a permutation product exactly when it is
  not the last product.**
* `permWf_plan`: **the planned record satisfies `PermWf`.**

## Proof strategy
The planner itself compares the number of `σ` evaluations and of sets with the key's. The number of
last-row evaluations is counted in the list of the proof's evaluations: `permEvals` lists one for
each set but the last, and no other family has an evaluation of a permutation product. The size of
a set is bounded by memory: the degree is the number of the quotient's limbs plus one, and each
limb takes four words below the end of memory.

## Assumptions
The end of memory is below `2^32` (`permWf_plan`).

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Quotient/Plans.lean` (`permPlan`), `Midfall/Gen/Plan/Protocol.lean` (`permEvals`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Reference
open Midfall.Spec
open Midfall.Proofs.Quotient (mapM_ok forall₂_mem InMap)

/-! ### The commitments of the proof -/

section
variable {I : GenInput} {s : QuotientSizes} {p : Plan}

/-- The proof has at least `degree - 1` commitments: the limbs of the quotient. -/
theorem coms_ge (h : Checked I s p) : I.vk.csDegree - 1 ≤ p.layout.commitmentG1s := by
  have h1 : p.layout.numQuotients = I.vk.csDegree - 1 := by
    have := h.counts.2.2
    change p.protocol.limbs = _
    rw [h.protocol]
    exact this
  rw [← h1, LayoutPlan.commitmentG1s]
  exact Nat.le_add_left _ _

/-- The proof has a commitment. -/
theorem coms_pos (h : Checked I s p) (hd : 2 < I.vk.csDegree) : 0 < p.layout.commitmentG1s := by
  have := coms_ge h; omega

variable (p) in
/-- The scratch of the quotient, after its state, ends below the end of memory: `stack` words, at
    least the 192 bytes of a frame of `modexp`. The scratch counts from the end of the state; the
    memory map's region `stack` begins `gate` words later. -/
theorem tmp_top : p.layout.quotientTmp + 32 * p.layout.quotientStateWords +
    max (32 * p.layout.quotientStackWords) modexpBytes ≤ p.layout.traceMptr :=
  (Midfall.Proofs.Lowering.roundUp_max (by iterate 15 apply List.mem_cons_of_mem
                                           exact List.mem_cons_self)).1

variable (p) in
/-- The commitments are below the end of memory, 128 bytes each. -/
theorem coms_top : 128 * p.layout.commitmentG1s ≤ p.layout.traceMptr := by
  have h1 := tmp_top p
  have h2 : 128 * p.layout.commitmentG1s ≤ p.layout.quotientTmp :=
    (Nat.le_add_left (128 * p.layout.commitmentG1s) p.layout.commsBase).trans (Nat.le_add_right _ _)
  omega

/-- **The interpreter's stack has at least six words**, when no word of the scratch is set aside for
    the gates (`hg`: the sizes are the interpreter's). -/
theorem stack_top (hg : p.quotient.gate = 0) :
    p.layout.mainMap.stack + 192 ≤ p.layout.mainMap.top := by
  have h1 := tmp_top p
  have h3 : modexpBytes = 192 := rfl
  have h4 : p.layout.mainMap.stack =
      p.layout.quotientTmp + 32 * (p.layout.quotientStateWords + p.quotient.gate) := rfl
  have h5 : p.layout.mainMap.top = p.layout.traceMptr := rfl
  omega

end

/-! ### The last-row evaluations -/

section
variable (P : ProtocolPlan)

/-- The evaluations of the permutation products from number `i` on: there is a last-row one for each
    but the last. -/
theorem mem_permEvals (h : P.rotationLast ≠ 0) (k : Nat) : ∀ n i : Nat,
    ((.permProduct 0 k, -(P.rotationLast : Int)) : CommitSlot × Int) ∈ P.permEvals i n ↔
      i ≤ k ∧ k + 1 < i + n
  | 0, i => by simp only [ProtocolPlan.permEvals, List.not_mem_nil, false_iff]; omega
  | n + 1, i => by
      have h1 : -(P.rotationLast : Int) ≠ 0 := by omega
      have h2 : -(P.rotationLast : Int) ≠ 1 := by omega
      simp only [ProtocolPlan.permEvals, List.mem_append, List.mem_cons, Prod.mk.injEq, h1, h2,
        and_false, List.not_mem_nil, or_false, false_or, mem_permEvals h k n (i + 1)]
      split
      · simp only [List.not_mem_nil, false_or]; omega
      · simp only [List.mem_cons, Prod.mk.injEq, CommitSlot.permProduct.injEq, true_and, and_true,
          List.not_mem_nil, or_false]
        omega

/-- No lookup has an evaluation of a permutation product. -/
theorem not_mem_lookupEvals (k : Nat) (r : Int) : ∀ (ns : List Nat) (l : Nat),
    ((.permProduct 0 k, r) : CommitSlot × Int) ∉ ProtocolPlan.lookupEvals l ns
  | [], l => by simp [ProtocolPlan.lookupEvals]
  | n :: ns, l => by
      have := not_mem_lookupEvals k r ns (l + 1)
      simp [ProtocolPlan.lookupEvals, this]

/-- **The proof has the last-row evaluation of product `k` exactly when `k` is not the last.** -/
theorem last_mem (h : P.rotationLast ≠ 0) (k : Nat) :
    (P.evalIndex (.permProduct 0 k) (-(P.rotationLast : Int))).isSome =
      decide (k + 1 < P.permSets) := by
  rw [ProtocolPlan.evalIndex, Bool.eq_iff_iff, decide_eq_true_iff, List.isSome_idxOf?]
  simp only [ProtocolPlan.evals, List.mem_append, mem_permEvals P h, not_mem_lookupEvals]
  simp

end

/-- The numbers below `m` whose successor is below `m`: all but one. -/
theorem countP_range (m : Nat) : (List.range m).countP (fun i => decide (i + 1 < m)) = m - 1 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [List.range_succ, List.countP_append, List.countP_eq_length.2 fun i hi => by
      have := List.mem_range.1 hi; simpa using this]
    simp

/-! ### The record -/

/-- **The planned permutation record is well formed.** Hypotheses: `h`: the plan's facts. `hp`: the
    planner made the record `P`. `hm`, `hroom`: the planner's test of the memory map. `htop`: memory
    ends below `2^32`. -/
theorem permWf_plan {I : GenInput} {s : QuotientSizes} {p : Plan} (h : Checked I s p)
    {P : PermPlan} (hp : permPlan I.vk.cs I.vk.csDegree p.qWords = .ok P) {R : Room}
    (hm : DataFits p.quotientMap.toMainMap R) (hroom : P.scratchWords ≤ R.nst)
    (htop : p.layout.traceMptr < 2 ^ 32) :
    PermWf R P := by
  -- Strategy: the planner's own tests give the sizes; the addresses are those of `PlanWords`; the
  -- last-row evaluations are counted with `last_mem`.
  obtain ⟨vals, hv, hp⟩ := bind_ok hp
  dsimp only at hp
  split at hp; · cases hp
  next h0 =>
  split at hp; · cases hp
  next h1 =>
  split at hp; · cases hp
  next h2 =>
  cases hp
  rw [not_not] at h1 h2
  have hlen := (mapM_ok hv).length_eq
  have hc := coms_ge h
  have hpos := coms_pos h (by omega)
  have ht := coms_top p
  have hzs : p.qWords.zs = (List.range p.protocol.permSets).map fun i =>
      (p.evalAt (.permProduct 0 i) 0, p.evalAt (.permProduct 0 i) 1,
        p.evalPtr? (.permProduct 0 i) (-(p.protocol.rotationLast : Int))) := rfl
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_, ?_, fun w hw => ?_, fun w hw => ?_,
    fun z hz => ?_, hroom⟩
  · simp only [List.length_map]; rw [h2, hlen]
  · simp only [List.length_map]; rw [h1, hlen]
  · rw [hzs]
    simp only [List.filterMap_map, List.length_map, List.length_range,
      List.length_filterMap_eq_countP]
    refine (List.countP_congr fun i _ => ?_).trans (countP_range _)
    have := last_mem p.protocol (by rw [h.protocol]; exact Nat.succ_ne_zero _) i
    simp only [Function.comp, Option.isSome_map, Plan.evalPtr?, this]
  · obtain ⟨c, -, hc⟩ := forall₂_mem (mapM_ok hv) _ hw
    unfold liftQ Except.mapError at hc
    split at hc <;> cases hc
    exact (evalWord_in p ‹_›).dataAt hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (ha : a ∈ p.sigmaPtrs)
    exact (evalAt_in p hpos _ _).dataAt hm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    rw [hzs] at ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    refine ⟨(evalAt_in p hpos _ _).dataAt hm, (evalAt_in p hpos _ _).dataAt hm, fun w hw => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact (evalPtr?_in p ha).dataAt hm

end Midfall.Proofs.Coverage.Qvm
