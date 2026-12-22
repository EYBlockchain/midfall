import Midfall.Gen.Plan.Direct.Tree
import Midfall.Proofs.Quotient.Direct.Offset
import Midfall.Proofs.Quotient.Direct.Program

/-!
# Midfall.Proofs.Quotient.Direct.Uses: what a gate reads was planned

## Purpose
The function of a gate identity reads limbs of vectors, entries of tables, and coefficient lists.
The section copies or computes the vectors and tables before. This file proves that every vector and
table that a gate reads is in the lists that the section goes through, and that the lengths of the
coefficient lists are those of the vectors. Layer: the quotient compiler (SPEC §7).

## Main definitions
* `DExpr.Fitted`: every coefficient list is as long as the vector or table that it is for.

## Main statements
* `recognize_fitted`, `strip_fitted`, `program_fitted`: every gate of a program is `Fitted`.
* `strip_reads`, `strip_sumVecs`, `strip_tables`, `strip_runs`: leaving out the factors 1 adds
  nothing.
* `Clean.vec_base`, `vec_shift`, `table_listed`: **in which list each vector and table of a gate
  is.** `Clean.table_vecs`, `Clean.shifted_base`: what they are computed from is listed too.
* `plain_area`, `shift_area`, `table_area`: **its area**, if it needs one.
* `find_user`: the first gate that reads a vector is not after any other one that does.

## Proof strategy
The recognizer makes the lists with the lengths of the vectors. The lists of the program are the
vectors and tables of all gates without repetitions, so membership goes through
`List.mem_eraseDups`.

## Assumptions
`Clean P`, which every program satisfies (`clean_program`).

## Not covered
That the words are written: `Midfall/Proofs/Algebra/Stages/Direct/Store.lean`.

## References
`Midfall/Gen/Plan/Direct/{Program,Recognize,Place}.lean`; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient.Direct
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Gen.Direct Midfall.Proofs
open Midfall.Proofs.Quotient

/-! ### Lengths -/

section
variable {F : Type}

/-- **Every coefficient list is as long as what it is multiplied with**: the vector of a sum, or the
    table of the products of two vectors. -/
def _root_.Midfall.Gen.Direct.DExpr.Fitted : DExpr F → Prop
  | .neg a => a.Fitted
  | .add a b | .mul a b => a.Fitted ∧ b.Fitted
  | .sum cs v => cs.length = v.len
  | .pairs cs x y => cs.length = x.len + y.len - 1
  | _ => True

variable [CommRing F] [DecidableEq F]

/-- A leaf for a sum has lists of the right length. -/
theorem matchSum_fitted {bs : List (Limbs F)} {e : NExpr} {d : DExpr F}
    (h : matchSum bs e = some d) : d.Fitted := by
  simp only [matchSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ts, -, h⟩ := h
  split at h
  · simp only [matchLinear, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, -, v, -, _, -, rfl⟩ := h
    simp [DExpr.Fitted, linearCoeffs]
  · simp only [Option.bind_eq_some_iff, matchPairs, Option.bind_eq_bind, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, x, -, y, -, _, -, _, -, rfl⟩ := h
    simp [DExpr.Fitted, degreeCoeffs]

/-- **The pass makes lists of the right length.** -/
theorem recognize_fitted (bs : List (Limbs F)) (e : NExpr) : (recognize bs e).Fitted := by
  induction e with
  | sum a b iha ihb =>
      simp only [recognize]
      cases h : matchSum bs (.sum a b) with
      | some d => exact matchSum_fitted h
      | none => exact ⟨iha, ihb⟩
  | prod a b iha ihb => exact ⟨iha, ihb⟩
  | neg a ih => exact ih
  | scaled a _ ih => exact ⟨ih, trivial⟩
  | _ => trivial

/-- Every gate of a program has lists of the right length. -/
theorem program_fitted {p : ℕ} {cs : ConstraintSystem (Fr p)} {L : QLayout} {deg : Nat}
    {P : DProgram (Fr p)} (h : program cs L deg = .ok P) : ∀ g ∈ P.gates, g.expr.Fitted := by
  obtain ⟨gs, -, h⟩ := bind_ok h
  obtain ⟨n, -, h⟩ := bind_ok h
  cases h
  simp only [List.forall_mem_map]
  exact fun g _ => recognize_fitted _ _

/-! ### Leaving out the factors 1 -/

/-- The rule for a product that `strip` makes smaller, for any list of leaves `f`. -/
private theorem strip_mul {A : Type} {f : DExpr F → List A}
    (hm : ∀ a b, f (.mul a b) = f a ++ f b) {a b : DExpr F} (ha : f a.strip ⊆ f a)
    (hb : f b.strip ⊆ f b) : f (DExpr.mul a b).strip ⊆ f (.mul a b) := by
  rw [DExpr.strip, hm]
  split
  · exact List.Subset.trans hb (List.subset_append_right ..)
  · split
    · exact List.Subset.trans ha (List.subset_append_left ..)
    · rw [hm]; exact List.append_subset.2 ⟨List.Subset.trans ha (List.subset_append_left ..),
        List.Subset.trans hb (List.subset_append_right ..)⟩

/-- A sum of two sublists. -/
private theorem app_sub {A : Type} {a a' b b' : List A} (ha : a' ⊆ a) (hb : b' ⊆ b) :
    a' ++ b' ⊆ a ++ b := List.append_subset.2 ⟨List.Subset.trans ha (List.subset_append_left ..),
      List.Subset.trans hb (List.subset_append_right ..)⟩

/-- The evaluations are among those before. -/
theorem strip_reads (e : DExpr F) : e.strip.reads ⊆ e.reads := by
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb => exact app_sub iha ihb
  | mul a b iha ihb => exact strip_mul (fun _ _ => rfl) iha ihb
  | _ => exact List.Subset.refl _

/-- The vectors are among those before. -/
theorem strip_sumVecs (e : DExpr F) : e.strip.sumVecs ⊆ e.sumVecs := by
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb => exact app_sub iha ihb
  | mul a b iha ihb => exact strip_mul (fun _ _ => rfl) iha ihb
  | _ => exact List.Subset.refl _

/-- The tables are among those before. -/
theorem strip_tables (e : DExpr F) : e.strip.tables ⊆ e.tables := by
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb => exact app_sub iha ihb
  | mul a b iha ihb => exact strip_mul (fun _ _ => rfl) iha ihb
  | _ => exact List.Subset.refl _

/-- The coefficient lists are among those before. -/
theorem strip_runs (e : DExpr F) : e.strip.runs ⊆ e.runs := by
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb => exact app_sub iha ihb
  | mul a b iha ihb => exact strip_mul (fun _ _ => rfl) iha ihb
  | _ => exact List.Subset.refl _

/-- The lengths stay right. -/
theorem strip_fitted {e : DExpr F} (h : e.Fitted) : e.strip.Fitted := by
  induction e with
  | neg a ih => exact ih h
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
      rw [DExpr.strip]
      split
      · exact ihb h.2
      · split
        · exact iha h.1
        · exact ⟨iha h.1, ihb h.2⟩
  | _ => exact h

end

/-! ### The lists of the program -/

section
variable {F : Type}

/-- A vector without a shift is its own base. -/
theorem base_self {v : Limbs F} (h : v.shift = none) : v.base = v := by
  cases v; cases h; rfl

variable [DecidableEq F] {P : DProgram F}

/-- **A vector that a gate sums over**, without its shift, is one of the vectors that the contract
    names. -/
theorem _root_.Midfall.Gen.Direct.Clean.vec_base (hP : Clean P) {g : GateFn F} (hg : g ∈ P.gates)
    {v : Limbs F} (hv : v ∈ g.expr.sumVecs) : v.base ∈ P.vectors := by
  refine List.mem_append_left _ (List.mem_filter.2 ⟨((hP.vecs g hg).1 v hv), ?_⟩)
  rw [List.contains_iff_mem]
  exact List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨v, List.mem_append_left _ hv, rfl⟩⟩

/-- **A vector with a shift that a gate sums over** is in the list of the shifted vectors. -/
theorem vec_shift {g : GateFn F} (hg : g ∈ P.gates) {v : Limbs F} (hv : v ∈ g.expr.sumVecs)
    (hs : v.shift.isSome = true) : v ∈ P.shifted := by
  simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
  exact ⟨⟨g, hg, hv⟩, hs⟩

/-- **A table that a gate reads** is in the list of the tables, under the gate's number. -/
theorem table_listed {g : GateFn F} (hg : g ∈ P.gates)
    {t : Limbs F × Limbs F} (ht : t ∈ g.expr.tables) : (g.gate, t) ∈ P.tables := by
  simp only [DProgram.tables, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
  exact ⟨g, hg, t, ht, rfl⟩

/-- The vectors of the listed tables have no shift and are among those that the contract names. -/
theorem _root_.Midfall.Gen.Direct.Clean.table_vecs (hP : Clean P) {t : Nat × Limbs F × Limbs F}
    (ht : t ∈ P.tables) : (t.2.1.shift = none ∧ t.2.1 ∈ P.vectors) ∧
      t.2.2.shift = none ∧ t.2.2 ∈ P.vectors := by
  simp only [DProgram.tables, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨g, hg, t, ht, rfl⟩ := ht
  have h := (hP.vecs g hg).2 t ht
  have key : ∀ v ∈ P.bases, (v = t.1 ∨ v = t.2) → v.shift = none ∧ v ∈ P.vectors := by
    intro v hv hv'
    have hs := (hP.base v hv).1
    refine ⟨hs, List.mem_append_left _ (List.mem_filter.2 ⟨hv, ?_⟩)⟩
    rw [List.contains_iff_mem]
    refine List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨v, List.mem_append_right _ ?_, base_self hs⟩⟩
    exact List.mem_flatMap.2 ⟨t, ht, by rcases hv' with rfl | rfl <;> simp⟩
  exact ⟨key _ h.1 (.inl rfl), key _ h.2 (.inr rfl)⟩

/-- The base of a listed shifted vector is among the vectors that the contract names. -/
theorem _root_.Midfall.Gen.Direct.Clean.shifted_base (hP : Clean P) {v : Limbs F}
    (hv : v ∈ P.shifted) : v.shift.isSome = true ∧ v.base ∈ P.vectors := by
  simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, List.mem_flatMap] at hv
  obtain ⟨⟨g, hg, hv⟩, hs⟩ := hv
  exact ⟨hs, hP.vec_base hg hv⟩

/-- A listed vector without a shift is one of the suggested ones. -/
theorem vectors_plain {v : Limbs F} (h : v ∈ P.vectors) (hs : v.shift = none) : v ∈ P.bases := by
  rcases List.mem_append.1 h with h | h
  · exact (List.mem_filter.1 h).1
  · simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, hs] at h
    simp at h

end

/-! ### Areas -/

section
variable {p : ℕ} {D : Placed p}

/-- **A listed vector without a shift is read where the evaluations are, or it is copied.** -/
theorem plain_area {v : Limbs (Fr p)} (h : v ∈ D.P.vectors) (hs : v.shift = none) :
    D.adjacent v = true ∨ v ∈ D.copied := by
  by_cases ha : D.adjacent v = true
  · exact .inl ha
  · refine .inr (List.mem_filter.2 ⟨h, ?_⟩)
    simp [hs, Bool.eq_false_of_not_eq_true ha]

/-- A copied vector is not read where the evaluations are, has no shift, and has an area. -/
theorem copied_spec {v : Limbs (Fr p)} (h : v ∈ D.copied) :
    D.adjacent v = false ∧ v.shift = none ∧ Area.vec v ∈ D.areas := by
  have h1 := (List.mem_filter.1 h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h1
  exact ⟨h1.2, h1.1, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))⟩

/-- A shifted vector is never read where the evaluations are. -/
theorem shift_not_adjacent {v : Limbs (Fr p)} (h : v.shift.isSome = true) :
    D.adjacent v = false := by
  have : v.shift.isNone = false := by
    cases h' : v.shift <;> simp_all
  simp [Placed.adjacent, this]

/-- A shifted vector has an area. -/
theorem shift_area {v : Limbs (Fr p)} (h : v ∈ D.P.shifted) : Area.vec v ∈ D.areas :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-- A table has an area. -/
theorem table_area {t : Nat × Limbs (Fr p) × Limbs (Fr p)} (h : t ∈ D.P.tables) :
    Area.tab t ∈ D.areas :=
  List.mem_append_right _ (List.mem_map_of_mem h)

/-- **The first gate that has a property is among the first `n + 1`** if gate `n` has it. -/
theorem find_user {A : Type} {q : A → Bool} {l : List A} {n : Nat} {g : A} (h : l[n]? = some g)
    (hq : q g = true) : ∃ u ∈ l.take (n + 1), l.find? q = some u := by
  have hg : g ∈ l.take (n + 1) := List.mem_iff_getElem?.2 ⟨n, by simp [h]⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨g, hg, hq⟩)
  refine ⟨u, List.mem_of_find?_eq_some hu, ?_⟩
  rw [← List.take_append_drop (n + 1) l, List.find?_append, hu]; rfl

end

end Midfall.Proofs.Quotient.Direct
