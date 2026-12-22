import Midfall.Gen.Plan.Build
import Midfall.Proofs.Coverage.Sections.Quotient.Families
import Midfall.Proofs.Coverage.Sections.Quotient.PlanFamilies
import Midfall.Proofs.Quotient.Chunks

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.FamiliesPlan: the families of a planned direct quotient

## Purpose
The functions of the permutation argument, the lookups and the trash arguments are accepted when
their records are well formed (`FamiliesWf`). This file proves that for the records that the planner
of the direct quotient makes. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `countsFit_plan`: **the program counts as many identities as the planned records have.**
* `familiesWf_plan`: **the records of a planned direct quotient are well formed.**

## Proof strategy
The records come from the same planners as the interpreter's, so `permWf_plan`, `lookupsWf_plan` and
`trashWf_plan` hold for them. The room for their tables is what `directSizes` adds to the areas of
the gates. For the counts, the list of the numbers and the list of the records are two passes over
the lookups of the key, and are compared entry by entry.

## Assumptions
Memory ends below `2^32`, and its regions are in order (`MainMap.ok`).

## Not covered
That the planner succeeds.

## References
`Midfall/Gen/Plan/Quotient/Program.lean` (`countsOf`), `Plans.lean`; PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Assumptions Midfall.Reference
open Midfall.Proofs Midfall.Proofs.Quotient

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords}

/-- **One lookup**: the number of its identities, counted from the key, is that of its record. -/
theorem lookupCount_plan {i j : Nat} {l : LogupBatchedArgument (Fr p)}
    {w : Nat × List Nat × Nat × Nat} {k : Nat} {q : LookupPlan}
    (hk : lookupCount deg i l = .ok k) (hq : lookupPlan cs deg W j l w = .ok q) :
    k = lookupIdents q := by
  unfold lookupPlan at hq
  dsimp only at hq
  split at hq; swap; · cases hq
  next c hc =>
  obtain ⟨c', e, hq⟩ := bind_ok hq
  cases e
  obtain ⟨chunks, h1, hq⟩ := bind_ok hq
  split at hq; · cases hq
  next h2 =>
  obtain ⟨table, -, hq⟩ := bind_ok hq
  obtain ⟨sel, -, hq⟩ := bind_ok hq
  cases hq
  have h3 := (mapM_ok h1).length_eq
  rw [Array.length_toList] at h3
  rw [lookupCount, (chunkByDegree_ok hc).1] at hk
  cases hk
  rw [lookupIdents, List.length_zip, List.length_map]
  dsimp only
  omega

/-- **All lookups**: the two lists, entry by entry. -/
theorem lookupCounts_plan : ∀ {l : List (LogupBatchedArgument (Fr p))}
    {ws : List (Nat × List Nat × Nat × Nat)} {n : Nat} {ks : List Nat} {ls : List LookupPlan},
    ws.length = l.length →
    List.Forall₂ (fun x k => lookupCount deg x.2 x.1 = .ok k) (l.zipIdx n) ks →
    List.Forall₂ (fun x q => lookupPlan cs deg W x.2 x.1.1 x.1.2 = .ok q)
      ((l.zip ws).zipIdx n) ls → ks = ls.map lookupIdents
  | [], _, _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _ :: _, [], _, _, _, h, _, _ => by cases h
  | a :: l, w :: ws, n, _, _, h, h1, h2 => by
      rw [List.zipIdx_cons] at h1
      rw [List.zip_cons_cons, List.zipIdx_cons] at h2
      cases h1 with
      | cons a1 b1 =>
        cases h2 with
        | cons a2 b2 =>
          rw [List.map_cons, lookupCount_plan a1 a2,
            lookupCounts_plan (by simpa using h) b1 b2]

/-- Without columns the permutation argument has no sets. -/
theorem permPlan_sets {pp : PermPlan} (hp : permPlan cs deg W = .ok pp) (h : pp.vals = []) :
    pp.m = 0 := by
  obtain ⟨vals, hv, hp⟩ := bind_ok hp
  dsimp only at hp
  split at hp; · cases hp
  split at hp; · cases hp
  split at hp; · cases hp
  next h2 =>
  cases hp
  have h1 := (mapM_ok hv).length_eq
  rw [show vals = [] from h, List.length_nil] at h1
  have h2 := not_not.1 h2
  rw [h1] at h2
  simp only [PermPlan.m, List.length_map, h2]
  exact Nat.div_eq_of_lt (by omega)

/-- **The program counts as many identities as the planned records have.** -/
theorem countsFit_plan {c : Counts} (hc : countsOf cs deg = .ok c) {pp : PermPlan}
    (hp : permPlan cs deg W = .ok pp) {ls : List LookupPlan} (hl : lookupPlans cs deg W = .ok ls)
    {ts : List QTrash} (ht : trashTerms cs W = .ok ts) : CountsFit c pp ls ts := by
  -- Strategy: the permutation by arithmetic on the number of sets; the lookups by
  -- `lookupCounts_plan`; the trash arguments are one record each.
  obtain ⟨a, h1, hc⟩ := bind_ok hc
  obtain ⟨ks, h2, hc⟩ := bind_ok hc
  cases hc
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨vals, -, hp⟩ := bind_ok hp
    dsimp only at hp
    split at hp; · cases hp
    next h3 =>
    split at hp; · cases hp
    split at hp; · cases hp
    next h4 =>
    cases hp
    have h4 := not_not.1 h4
    rw [Array.length_toList] at h4
    simp only [PermPlan.m, List.length_map, h4]
    unfold permCount at h1
    split at h1; · cases h1
    split at h1
    · next h5 =>
      cases h1
      rw [h5, ite_eq_left (Nat.div_eq_of_lt (by omega))]
    · next h5 =>
      cases h1
      have h6 : 0 < (cs.permutation.columns.size + (deg - 2) - 1) / (deg - 2) :=
        Nat.div_pos (by omega) (by omega)
      rw [ite_eq_right (by omega)]
      omega
  · unfold lookupPlans at hl
    dsimp only at hl
    split at hl; · cases hl
    next h3 =>
    exact congrArg List.sum (lookupCounts_plan (not_not.1 h3) (mapM_ok h2) (mapM_ok hl))
  · unfold trashTerms at ht
    dsimp only at ht
    split at ht; · cases ht
    next h3 =>
    have h4 := (mapM_ok ht).length_eq
    rw [List.length_zip, not_not.1 h3, Nat.min_self, Array.length_toList] at h4
    exact h4

end

/-- **The records of the families of a planned direct quotient are well formed**, in the memory of
    the main block. Reading guide:
    * `h`: `p` is the plan of the input `I` (`checked_of_plan`).
    * `hd`, `hs`: `d` is its direct quotient, and the memory map of `p` was made for its sizes.
    * `hm`, `htop`: the regions of memory are in order and end below `2^32`. -/
theorem familiesWf_plan {I : GenInput} {s : QuotientSizes} {p : Plan} (h : Checked I s p)
    {d : DirectPlan} (hd : p.directPlan = .ok d)
    (hs : p.quotient = Direct.directSizes (p.placed d) d.perm d.lookups)
    (hm : p.layout.mainMap.ok = true) (htop : p.layout.traceMptr < 2 ^ 32) :
    FamiliesWf (mainRoom p.layout.mainMap) (p.placed d) d.perm d.lookups d.trash := by
  -- Strategy: the planner's steps; the sizes of the scratch; then field by field.
  obtain ⟨P, h1, hd⟩ := bind_ok hd
  obtain ⟨pp, h2, hd⟩ := bind_ok hd
  obtain ⟨ls, h3, hd⟩ := bind_ok hd
  obtain ⟨ts, h4, hd⟩ := bind_ok hd
  cases hd
  have hD : DataFits p.quotientMap.toMainMap (mainRoom p.layout.mainMap) := mainRoom_data hm
  obtain ⟨gs, -, h1⟩ := bind_ok h1
  obtain ⟨c, hc, h1⟩ := bind_ok h1
  cases h1
  have hroom : scratchWords pp ls ≤ (mainRoom p.layout.mainMap).nst := by
    have e1 := tmp_top p
    have e2 : p.layout.quotientStackWords = p.quotient.stack := rfl
    have e3 : p.quotient.stack = p.quotient.gate + scratchWords pp ls := by rw [hs]; rfl
    have e4 : p.layout.mainMap.stack =
        p.layout.quotientTmp + 32 * (p.layout.quotientStateWords + p.quotient.gate) := rfl
    have e5 : p.layout.mainMap.top = p.layout.traceMptr := rfl
    simp only [mainRoom]
    omega
  have hpos : 0 < p.layout.commitmentG1s := by
    obtain ⟨vals, -, h2⟩ := bind_ok h2
    dsimp only at h2
    split at h2; · cases h2
    next h0 => rw [h.input] at h0; exact coms_pos h (by omega)
  have h2' := h2
  rw [h.input] at h2'
  refine ⟨?_, fun h0 => ?_, fun h0 => ?_, (slot_in p .trash).dataAt hD,
    trashWf_plan hpos h4 hD, fun h0 => ?_, countsFit_plan hc h2 h3 h4⟩
  · have hN := namedWf_plan hD
    exact ⟨hN.theta, hN.beta, hN.gamma, hN.x, hN.l0, hN.lLast, hN.lBlind⟩
  · refine permWf_plan h h2' hD (le_trans ?_ hroom) htop
    rw [scratchWords, ite_eq_right (c := pp.vals.isEmpty = true) (by simpa using h0)]
    exact Nat.le_max_left _ _
  · refine lookupsWf_plan hpos h3 hD (le_trans ?_ hroom)
    rw [scratchWords, ite_eq_right (c := ls.isEmpty = true) (by simpa using h0)]
    exact Nat.le_max_right _ _
  · exact permPlan_sets h2 h0

end Midfall.Proofs.Coverage.Qvm
