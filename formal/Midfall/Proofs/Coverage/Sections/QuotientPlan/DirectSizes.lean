import Midfall.Gen.Plan.Direct.Condition
import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectMoved
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Families
import Midfall.Proofs.QuotientPart

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectSizes: the direct quotient's two runs agree

## Purpose
The planner runs the direct quotient's compiler for the plan without sizes, takes the sizes from
the result, and runs it again for the plan with these sizes. This file proves that the second run
has the sizes that the first one gave, so the memory map fits the code; and that both runs succeed
under the condition `DirectOk`. Layer: coverage, half C2 (SPEC §5.7); also used to read off the
steps of a successful `Plan.build`.

## Main definitions
None.

## Main statements
* `bases_queried`: every limb of a vector is an advice query of the key.
* `program_bases`: the same for the vectors of a program.
* `areas_resize`: **the areas are the same at both runs**: a vector whose limbs are neighbours in
  the first memory map has neighbours in the second.
* `areaWords_le`: the areas have at most the words that `DirectOk` counts.
* `tableWordsOf_val`: the words in the key contract are the program's table.
* `directOf`: **the sizes of the first run are those of the second.**
* `directPlan_total`: **both runs succeed** under `DirectOk`.

## Proof strategy
The program is the same in both runs (`program_up`). Which vectors are copied depends on the
addresses of their limbs. Each limb is a query of the key, so the proof has an evaluation for it,
and all evaluations move by the same distance (`moved_resize`). The scratch of the permutation
argument and of the lookups depends on lengths that come from the key.

## Assumptions
None.

## Not covered
The bounds of the memory map (`QuotientPlan/Key.lean`), and that the key contract accepts
(`QuotientPlan.lean`).

## References
PLAN §3, decision 107; ADR 0009; `Midfall/Gen/Plan/Build.lean` (`Plan.completeDirect`);
`Midfall/Gen/Plan/Direct/Place.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Gen.Direct Midfall.Proofs.Quotient Midfall.Assumptions

/-! ### The vectors -/

/-- **Every limb of a vector is a query**, and no vector of the list has a shift. -/
theorem bases_queried {F : Type} [CommRing F] [DecidableEq F] {q : Nat → Int → Bool}
    {es : List NExpr} {v : Limbs F} (h : v ∈ bases F q es) :
    v.shift = none ∧ ∀ i < v.len, q (v.first + i) v.rot = true := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  have h1 := (List.mem_filter.1 hs).2
  rw [Bool.and_eq_true, List.all_eq_true] at h1
  exact ⟨rfl, fun i hi => h1.2 i (List.mem_range.2 hi)⟩

/-- **Every limb of a vector of a program is an advice query of the key.** -/
theorem program_bases {p : ℕ} {cs : ConstraintSystem (Fr p)} {L : QLayout} {deg : Nat}
    {P : DProgram (Fr p)} (h : program cs L deg = .ok P) {v : Limbs (Fr p)} (hv : v ∈ P.bases) :
    v.shift = none ∧ ∀ i < v.len, (cs.adviceQueries.any fun q =>
      q.1.index == v.first + i && q.2.int == v.rot) = true := by
  obtain ⟨gs, -, h⟩ := bind_ok h
  obtain ⟨n, -, h⟩ := bind_ok h
  rw [← Except.ok.inj h] at hv
  dsimp only at hv
  exact bases_queried hv

/-- **An advice query has an evaluation in the proof.** -/
theorem advice_read {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Checked I q p) {c : Nat}
    {rot : Int} (hq : (I.vk.cs.adviceQueries.any fun q => q.1.index == c && q.2.int == rot) =
      true) : ∃ a, p.qLayout.advice c rot = some a := by
  have hm : (CommitSlot.advice 0 c, rot) ∈ p.protocol.evals := by
    obtain ⟨x, hx, h1⟩ := Array.any_eq_true'.1 hq
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
    rw [h.protocol]
    simp only [ProtocolPlan.evals, List.mem_append]
    refine .inl (.inl (.inl (.inl (.inl (.inr ?_)))))
    refine List.mem_map.2 ⟨(c, rot), ?_, rfl⟩
    simp only [ProtocolPlan.ofKey, queryKeys]
    exact List.mem_map.2 ⟨x, by simpa using hx, by rw [h1.1, h1.2]⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hm)
  exact ⟨_, by change (p.protocol.evals.idxOf? _).map _ = _; rw [hi]; rfl⟩

/-- The address of a limb with an evaluation. -/
theorem addr_advice {p : Plan} {d : DirectPlan} {c : Nat} {rot : Int} {a : Nat}
    (h : p.qLayout.advice c rot = some a) : (p.placed d).addr (.advice c rot) = a := by
  simp only [Plan.placed, Direct.placed, Direct.readAddr, evalWord, h]
  rfl

section
variable {I : GenInput} {p : Plan} (h : Checked I ⟨0, 0, 0, 0, 0⟩ p) (s : QuotientSizes)
include h

/-- The compiler of the direct quotient, for the plan with other sizes. -/
theorem program_resize : program I.vk.cs (resize p s).qLayout I.vk.csDegree =
    program I.vk.cs p.qLayout I.vk.csDegree :=
  program_up (moved_resize h.quotient s) _

/-- **A vector without a shift is read in place at both runs or at none.** -/
theorem adjacent_resize {d d' : DirectPlan} {v : Limbs (Fr r)}
    (hv : ∀ i < v.len, (I.vk.cs.adviceQueries.any fun q =>
      q.1.index == v.first + i && q.2.int == v.rot) = true) :
    ((resize p s).placed d').adjacent v = (p.placed d).adjacent v := by
  have h1 : ∀ i < v.len, ((resize p s).placed d').addr (v.read i) =
      (p.placed d).addr (v.read i) + dist s := fun i hi => by
    obtain ⟨a, ha⟩ := advice_read h (hv i hi)
    have ha' : (resize p s).qLayout.advice (v.first + i) v.rot = some (a + dist s) := by
      have := (moved_resize h.quotient s).advice (v.first + i) v.rot
      change (resize p s).qLayout.advice _ _ = (p.qLayout.advice _ _).map _ at this
      rw [this, ha]; rfl
    rw [Limbs.read, addr_advice ha, addr_advice ha']
  unfold Placed.adjacent
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [beq_iff_eq, beq_iff_eq, h1 i hi, h1 0 (by omega)]
  omega

/-- **The areas are the same at both runs**, for the same program. -/
theorem areas_resize {d d' : DirectPlan} (hd : program I.vk.cs p.qLayout I.vk.csDegree =
    .ok d.program) (he : d'.program = d.program) :
    ((resize p s).placed d').areas = (p.placed d).areas := by
  have hP : ((resize p s).placed d').P = (p.placed d).P := he
  have hc : ((resize p s).placed d').copied = (p.placed d).copied := by
    unfold Placed.copied
    rw [hP]
    refine List.filter_congr fun v hv => ?_
    by_cases hs : v.shift = none
    · rw [adjacent_resize h s (d := d) (d' := d') fun i hi => ?_]
      rcases List.mem_append.1 hv with hv | hv
      · have hb := (List.mem_filter.1 hv).1
        exact (program_bases hd hb).2 i hi
      · have := (List.mem_filter.1 (List.mem_eraseDups.1 hv)).2
        rw [hs] at this; cases this
    · have : v.shift.isNone = false := by cases hv : v.shift <;> simp_all
      rw [this]; rfl
  unfold Placed.areas
  rw [hc, hP]

end

/-! ### The number of words -/

/-- Words of a part of a list are at most those of the list. -/
theorem sum_filter_le {α : Type} (f : α → Nat) (q : α → Bool) (l : List α) :
    ((l.filter q).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
      rw [List.filter_cons]
      split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- **The areas have at most the words that the condition counts**: the vectors that are read in
    place have no area. -/
theorem areaWords_le (D : Placed r) : D.areaWords ≤ viewWords D.P := by
  have h1 : (D.copied.map (·.len)).sum + (D.P.shifted.map (·.len)).sum ≤
      (D.P.vectors.map (·.len)).sum := by
    have h2 : D.copied = (D.P.bases.filter (D.P.usedBases.contains ·)).filter
        fun v => v.shift.isNone && !D.adjacent v := by
      unfold Placed.copied DProgram.vectors
      rw [List.filter_append]
      refine (congrArg _ (List.filter_eq_nil_iff.2 fun v hv => ?_)).trans (List.append_nil _)
      have := (List.mem_filter.1 (List.mem_eraseDups.1 hv)).2
      cases hs : v.shift <;> simp_all
    rw [h2, DProgram.vectors, List.map_append, List.sum_append]
    exact Nat.add_le_add_right (sum_filter_le _ _ _) _
  have h3 : ∀ l : List (Nat × Limbs (Fr r) × Limbs (Fr r)),
      ((l.map Area.tab).map Area.size).sum ≤
        (l.map fun t => t.2.1.len + t.2.2.len).sum := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons t l ih => simp only [List.map_cons, List.sum_cons, Area.size]; omega
  have h4 : ∀ l : List (Limbs (Fr r)), ((l.map Area.vec).map Area.size).sum =
      (l.map (·.len)).sum := fun l => by rw [List.map_map]; rfl
  have h5 := h3 D.P.tables
  simp only [Placed.areaWords, Placed.areas, List.map_append, List.sum_append, h4, viewWords]
  omega

/-! ### The two runs -/

/-- **The words that the direct quotient puts into the key's table** are the program's table: the
    comment lines before the first word of a part change no value. -/
theorem tableWordsOf_val (D : Placed r) :
    (tableWordsOf D).map (·.val) = D.P.tableWords.map fun c => c.val := by
  have hh : ∀ (t : List String) (ws : List TableWord),
      (headWords t ws).map (·.val) = ws.map (·.val) := fun t ws => by cases ws <;> rfl
  have hz : ∀ (l : List (Fr r)) (f : Fr r × Nat → TableWord) (n : Nat),
      (∀ w, (f w).val = w.1.val) → ((l.zipIdx n).map f).map (·.val) = l.map fun c => c.val := by
    intro l f n hf
    induction l generalizing n with
    | nil => rfl
    | cons c l ih => rw [List.zipIdx_cons, List.map_cons, List.map_cons, List.map_cons, ih, hf]
  have hr : ∀ l : List (RunKind × List (Fr r)), ∀ f : RunKind × List (Fr r) → List TableWord,
      (∀ c, (f c).map (·.val) = c.2.map fun x => x.val) →
      (l.flatMap f).map (·.val) = (l.flatMap (·.2)).map fun x => x.val := by
    intro l f hf
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, ih, hf]
  unfold tableWordsOf DProgram.tableWords
  rw [List.map_append, List.map_append, hh, hr _ _ fun c => ?_]
  · rw [List.map_map]; rfl
  · dsimp only
    rw [hh, hz _ _ _ fun _ => rfl]

/-- **The sizes of the first run are those of the second.**

    In words: let `p` be a plan without sizes, `d` the result of the direct quotient's planner for
    it, and `s` the sizes of `d`. If the planner also returns `d'` for `p` with the sizes `s`, then
    `s` are the sizes of `d'`, at the addresses of the second plan. So the memory map, which is made
    from `s`, has room for the code, which is made from `d'`.

    What it does not say: that the second run succeeds (`directPlan_total`).

    Used by `build_inv` and `complete_ok`. -/
theorem directOf {I : GenInput} {p : Plan} (h : Checked I ⟨0, 0, 0, 0, 0⟩ p) {d d' : DirectPlan}
    (hd : p.directPlan = .ok d)
    (hd' : (resize p (directSizes (p.placed d) d.perm d.lookups)).directPlan = .ok d') :
    DirectOf (resize p (directSizes (p.placed d) d.perm d.lookups)) d' := by
  generalize hs : directSizes (p.placed d) d.perm d.lookups = s at hd' ⊢
  obtain ⟨a1, a2, a3, -⟩ := directPlan_inv hd
  obtain ⟨b1, b2, b3, -⟩ := directPlan_inv hd'
  have hi : (resize p s).input = I := h.input
  rw [hi] at b1 b2 b3
  rw [h.input] at a1 a2 a3
  have he : d'.program = d.program := by
    rw [program_resize h s, a1] at b1; exact (Except.ok.inj b1).symm
  have hP : ((resize p s).placed d').P = (p.placed d).P := he
  obtain ⟨p1, p2⟩ := permPlan_len a2
  obtain ⟨q1, q2⟩ := permPlan_len b2
  refine ⟨hd', ?_⟩
  change s = _
  have hw : ((resize p s).placed d').areaWords = (p.placed d).areaWords := by
    unfold Placed.areaWords; rw [areas_resize h s a1 he]
  refine hs.symm.trans ?_
  unfold directSizes
  rw [hw, hP, scratchWords_eq (q1.trans p1.symm) (q2.trans p2.symm)
    ((lookupPlans_len b3).trans (lookupPlans_len a3).symm)]

/-- The condition says that every part of the families can be read. -/
theorem _root_.Midfall.Gen.Direct.DirectOk.lowered {p : ℕ} {cs : ConstraintSystem (Fr p)}
    {deg : Nat} {W : QWords} (h : DirectOk cs deg W) : Lowered cs deg W.toQLayout :=
  ⟨fun e he => isSome_ok (h.others e he), fun c hc => isSome_ok (h.columns c hc)⟩

/-- **Both runs of the planner succeed** when the key's gates, lookups and trash arguments can be
    read. For any sizes `s`: the second run is at the addresses for `s`. -/
theorem directPlan_total {I : GenInput} {p : Plan} (h : Checked I ⟨0, 0, 0, 0, 0⟩ p)
    (hQ : DirectOk I.vk.cs I.vk.csDegree p.qWords) : ∃ d, p.directPlan = .ok d ∧
      ∀ s, ∃ d', (resize p s).directPlan = .ok d' ∧ d'.program = d.program := by
  obtain ⟨P, hP⟩ := isSome_ok hQ.lowers
  have hdeg : 2 < I.vk.csDegree := by
    obtain ⟨gs, -, h'⟩ := bind_ok hP
    obtain ⟨n, hn, -⟩ := bind_ok h'
    exact degree_of_counts hn
  have key : ∀ s, (Lowered I.vk.cs I.vk.csDegree (resize p s).qWords.toQLayout) →
      program I.vk.cs (resize p s).qLayout I.vk.csDegree = .ok P →
      ∃ d', (resize p s).directPlan = .ok d' ∧ d'.program = P := fun s hL hP => by
    have hW := wordCounts_plan h s
    obtain ⟨perm, w1⟩ := permPlan_total hdeg hW hL
    obtain ⟨ls, w2⟩ := lookupPlans_total hW hL h.chunks
    obtain ⟨ts, w3⟩ := trashTerms_total hW hL
    have hi : (resize p s).input = I := h.input
    refine ⟨⟨P, perm, ls, ts⟩, ?_, rfl⟩
    unfold Plan.directPlan
    simp only [hi, hP, w1, w2, w3, bind, Except.bind]
  obtain ⟨d, h1, h2⟩ := key p.quotient hQ.lowered hP
  refine ⟨d, h1, fun s => ?_⟩
  rw [h2]
  exact key s (hQ.lowered.up (moved_resize h.quotient s)) ((program_resize h s).trans hP)

end Midfall.Proofs.Coverage.QuotientPlan
