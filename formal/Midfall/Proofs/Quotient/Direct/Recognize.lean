import Midfall.Gen.Plan.Direct.Recognize
import Midfall.Gen.Plan.Direct.Tree
import Midfall.Proofs.Quotient.Direct.Program

/-!
# Midfall.Proofs.Quotient.Direct.Recognize: the recognizer does not change a value

## Purpose
The recognizer of the direct quotient (`Midfall/Gen/Plan/Direct/Recognize.lean`) writes two shapes
of sums as one leaf. This file proves that the expression has the same value afterwards. Layer:
algebra (SPEC §3), for the generator (§7.4).

## Main definitions
* `valN`: the value of a gate polynomial, when the evaluations and challenges have the values `ρ`.
* `Term.den`: the value of a term of a sum.

## Main statements
* `sumTerms_den`: a sum is the sum of its terms.
* `matchLinear_den`, `matchPairs_den`: a leaf has the value of the sum of the terms.
* `recognize_den`: **the recognizer preserves the value.**
* `strip_den`: leaving out the factors 1 preserves the value.

## Proof strategy
The coefficient of a column is defined as the sum of the coefficients of *all* terms with this
column. So the sum over the terms and the sum over the vector are the same double sum in two orders,
if each term's column lies in the vector, which `findVec` tests (`sum_groups`). For a sum of
products there is one more step: the coefficients by degree are, for all `i` and `j`, the
coefficients of the pairs `(i, j)`, and the double sum over `(i, j)` is the double sum over the
degree `t` and `i` (`sum_degrees`). The order tests of the recognizer are not used.

## Assumptions
None.

## Not covered
That `ρ` are the values of the evaluations in memory: `Midfall/Proofs/Algebra/Stages/Direct/`.

## References
PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient.Direct
open Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Gen.Direct

section
variable {F : Type} [CommRing F]

/-! ### Values -/

/-- **The value of a gate polynomial**, when the evaluations and challenges have the values `ρ`. A
    simple selector is 1. -/
def valN (ρ : Read → F) : NExpr → F
  | .const c => (c : F)
  | .selector _ => 1
  | .col k c rot _ => ρ (readOf k c rot)
  | .neg a => -valN ρ a
  | .sum a b => valN ρ a + valN ρ b
  | .prod a b => valN ρ a * valN ρ b
  | .scaled a c => valN ρ a * (c : F)

/-- The value of a term of a sum. -/
def _root_.Midfall.Gen.Direct.Term.den (ρ : Read → F) : Term F → F
  | .limb c col rot s => c * (ρ (.advice col rot) + s.getD 0)
  | .pair c x y => c * (ρ (.advice x.1 x.2) * ρ (.advice y.1 y.2))

/-! ### A sum is the sum of its terms -/

/-- `shiftedLimb` finds a column plus a constant only. -/
theorem shiftedLimb_val {ρ : Read → F} {e : NExpr} {s : Nat × Int × Nat}
    (h : shiftedLimb e = some s) : valN ρ e = ρ (.advice s.1 s.2.1) + (s.2.2 : F) := by
  unfold shiftedLimb at h
  split at h
  · cases h; rfl
  · cases h

/-- The terms of a sum add up to its value. -/
theorem chainTerms_val (ρ : Read → F) (e : NExpr) :
    ((chainTerms e).map (valN ρ)).sum = valN ρ e := by
  induction e with
  | sum a b iha _ =>
      rw [chainTerms]
      split
      · simp
      · simp [iha, valN]
  | _ => simp [chainTerms]

/-- A term without its coefficient. -/
theorem classifyInner_den {ρ : Read → F} {c : F} {e : NExpr} {t : Term F}
    (h : classifyInner c e = some t) : t.den ρ = c * valN ρ e := by
  unfold classifyInner at h
  split at h
  · cases h; simp [Term.den, valN, readOf]
  · cases h; simp [Term.den, valN, readOf]
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Term.den, shiftedLimb_val hs]

/-- What a term is. -/
theorem classify_den {ρ : Read → F} {e : NExpr} {t : Term F} (h : classify e = some t) :
    t.den ρ = valN ρ e := by
  unfold classify at h
  split at h
  · rw [classifyInner_den h]; rfl
  · rw [classifyInner_den h, one_mul]

/-- A list that `mapM` makes, element by element. -/
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β},
    l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by simp only [List.mapM_nil] at h; cases h; exact .nil
  | a :: l, r, h => by
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .cons hb (mapM_some hbs)

/-- A list of values, element by element, has the same sum. -/
theorem sum_of_forall₂ {α β : Type} {f : α → F} {g : β → F} {R : α → β → Prop} {l : List α}
    {r : List β} (h : List.Forall₂ R l r) (e : ∀ a b, R a b → g b = f a) :
    (r.map g).sum = (l.map f).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [e _ _ h, ih]

/-- **A sum is the sum of its terms.** -/
theorem sumTerms_den {ρ : Read → F} {e : NExpr} {ts : List (Term F)}
    (h : sumTerms e = some ts) : (ts.map (Term.den ρ)).sum = valN ρ e := by
  unfold sumTerms at h
  dsimp only at h
  split at h
  · cases h
  · rw [sum_of_forall₂ (mapM_some h) fun _ _ h => classify_den h, chainTerms_val]

/-! ### Sums over a range -/

/-- A sum over a range of numbers, as a list and as a finite set. -/
theorem sum_range_list (f : Nat → F) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

/-- **A sum with its numbers**: the sum over the positions of the list. -/
theorem sum_zipIdx {α : Type} (l : List α) (f : α → Nat → F) (d : α) :
    (l.zipIdx.map fun c => f c.1 c.2).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) i := by
  rw [← sum_range_list]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **Grouping by a number**: a sum of terms `c · g k` is the sum over `i` of `g i` times the sum of
    the coefficients of the terms with `k = i`, if all numbers are below `n`. -/
theorem sum_groups {α : Type} (n : Nat) (key : α → Nat) (c : α → F) (g : Nat → F) :
    ∀ ts : List α, (∀ t ∈ ts, key t < n) →
      ∑ i ∈ Finset.range n, ((ts.filter fun t => key t = i).map c).sum * g i =
        (ts.map fun t => c t * g (key t)).sum
  | [], _ => by simp
  | t :: ts, h => by
      rw [List.map_cons, List.sum_cons, ← sum_groups n key c g ts fun u hu => h u (by simp [hu])]
      have e : ∀ i, (((t :: ts).filter fun t => key t = i).map c).sum * g i =
          (if key t = i then c t * g i else 0) +
            ((ts.filter fun t => key t = i).map c).sum * g i := by
        intro i
        by_cases hi : key t = i <;> simp [hi, add_mul]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.2 (h t (by simp)))]

end

/-! ### The two shapes -/

section
variable {F : Type} [CommRing F] [DecidableEq F]

omit [CommRing F] [DecidableEq F] in
/-- A column that a vector has. -/
theorem has_spec {v : Limbs F} {c : Nat × Int} (h : v.has c = true) :
    c.2 = v.rot ∧ v.first ≤ c.1 ∧ c.1 - v.first < v.len := by
  simp only [Limbs.has, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

omit [CommRing F] [DecidableEq F] in
/-- Its evaluation is that of a limb. -/
theorem has_read {v : Limbs F} {c : Nat × Int} (h : v.has c = true) :
    v.read (c.1 - v.first) = .advice c.1 c.2 := by
  obtain ⟨h1, h2, h3⟩ := has_spec h
  rw [Limbs.read, h1, show v.first + (c.1 - v.first) = c.1 by omega]

/-- **A sum over columns as a leaf has the value of the sum.** -/
theorem matchLinear_den {ρ : Read → F} {bs : List (Limbs F)} {ts : List (F × Nat × Int × Option F)}
    {d : DExpr F} (h : matchLinear bs ts = some d) :
    d.den ρ = (ts.map fun t => t.1 * (ρ (.advice t.2.1 t.2.2.1) + t.2.2.2.getD 0)).sum := by
  -- Strategy: read off the tests; then `sum_groups` with the limb's number as the key.
  unfold matchLinear at h
  obtain ⟨t₀, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨v, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have hs : ∀ t ∈ ts, t.2.2.2 = t₀.2.2.2 := by
    simpa using (Option.guard_eq_some' _).1 h1
  obtain ⟨-, -, h3⟩ := findVec_mem h2
  have hv : ∀ t ∈ ts, v.has (t.2.1, t.2.2.1) = true := fun t ht =>
    h3 _ (List.mem_map_of_mem ht)
  rw [DExpr.den, sum_zipIdx _ (fun c i => c * Limbs.den ρ { v with shift := t₀.2.2.2 } i) 0]
  have e : ∀ i ∈ Finset.range v.len,
      (linearCoeffs v (ts.map fun t => (t.1, t.2.1))).getD i 0 =
        ((ts.filter fun t => t.2.1 - v.first = i).map (·.1)).sum := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    rw [linearCoeffs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, List.filter_map, List.map_map]
    congr 2
    refine List.filter_congr fun t ht => ?_
    have := has_spec (hv t ht)
    simp only [Function.comp, decide_eq_decide]
    dsimp only at this
    omega
  have hl : (linearCoeffs v (ts.map fun t => (t.1, t.2.1))).length = v.len := by
    simp [linearCoeffs]
  rw [hl, Finset.sum_congr rfl fun i hi => by rw [e i hi],
    sum_groups v.len (fun t => t.2.1 - v.first) (·.1) _ ts fun t ht => (has_spec (hv t ht)).2.2]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [Limbs.den, hs t ht]
  congr 2
  exact congrArg ρ (has_read (hv t ht))

omit [DecidableEq F] in
/-- **A double sum, by degree**: if the coefficient of `(i, j)` is `cs[i + j]`, then the sum over
    all `i < m` and `j < n` is the sum over the degrees `t` of `cs[t]` times the sum of the products
    with `i + j = t`. -/
theorem sum_degrees (m n : Nat) (cs : List F) (a b : Nat → F)
    (h : ∀ i < m, ∀ j < n, i + j < cs.length) :
    ∑ t ∈ Finset.range cs.length, cs.getD t 0 *
        (((List.range m).filter fun i => i ≤ t ∧ t - i < n).map fun i => a i * b (t - i)).sum =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, cs.getD (i + j) 0 * (a i * b j) := by
  -- Strategy: exchange the sums; for a given `i`, the degrees `t` that count are `i + j`, `j < n`.
  have h1 : ∀ t, (((List.range m).filter fun i => i ≤ t ∧ t - i < n).map
      fun i => a i * b (t - i)).sum =
      ∑ i ∈ Finset.range m, if i ≤ t ∧ t - i < n then a i * b (t - i) else 0 := by
    intro t
    rw [← sum_range_list]
    generalize List.range m = l
    induction l with
    | nil => rfl
    | cons i l ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
        by_cases hi : i ≤ t ∧ t - i < n
        · rw [ite_eq_left (by simpa using hi), ite_eq_left hi, List.map_cons, List.sum_cons]
        · rw [ite_eq_right (by simpa using hi), ite_eq_right hi, zero_add]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hin : i + n ≤ cs.length := by have := h i hi (n - 1) (by omega); omega
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hin) fun t _ ht => by
      rw [ite_eq_right (by have := Finset.mem_range.not.1 ht; omega), mul_zero],
    Finset.sum_range_add, Finset.sum_eq_zero fun t ht => by
      rw [ite_eq_right (by have := Finset.mem_range.1 ht; omega), mul_zero], zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- **A sum of products as a leaf has the value of the sum.** -/
theorem matchPairs_den {ρ : Read → F} {bs : List (Limbs F)}
    {ts : List (F × (Nat × Int) × (Nat × Int))} {d : DExpr F} (h : matchPairs bs ts = some d) :
    d.den ρ = (ts.map fun t =>
      t.1 * (ρ (.advice t.2.1.1 t.2.1.2) * ρ (.advice t.2.2.1 t.2.2.2))).sum := by
  -- Strategy: `sum_degrees`, then `sum_groups` twice: by the first column, then by the second.
  unfold matchPairs at h
  obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨-, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h3, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have h3 := (Option.guard_eq_some' _).1 h3
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h3
  obtain ⟨-, sx, hx⟩ := findVec_mem h1
  obtain ⟨-, sy, hy⟩ := findVec_mem h2
  have hx : ∀ t ∈ ts, x.has t.2.1 = true := fun t ht => hx _ (List.mem_map_of_mem ht)
  have hy : ∀ t ∈ ts, y.has t.2.2 = true := fun t ht => hy _ (List.mem_map_of_mem ht)
  generalize hcs : degreeCoeffs x y (ts.map fun t => (t.1, t.2.1.1, t.2.2.1)) = cs at h3 ⊢
  rw [DExpr.den, sum_zipIdx _ (fun c i => c * tableDen ρ x y i) 0]
  simp only [tableDen]
  rw [sum_degrees x.len y.len cs _ _ fun i hi j hj =>
    (List.getElem?_eq_some_iff.1 (h3 i hi j hj)).1]
  have e : ∀ i ∈ Finset.range x.len, ∀ j ∈ Finset.range y.len, cs.getD (i + j) 0 =
      (((ts.filter fun t => t.2.1.1 - x.first = i).filter
        fun t => t.2.2.1 - y.first = j).map (·.1)).sum := by
    intro i hi j hj
    rw [List.getD_eq_getElem?_getD, h3 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj),
      Option.getD_some, pairCoeff, List.filter_map, List.map_map, List.filter_filter]
    congr 2
    refine List.filter_congr fun t ht => ?_
    have h4 := has_spec (hx t ht)
    have h5 := has_spec (hy t ht)
    simp only [Function.comp, ← Bool.decide_and, decide_eq_decide]
    omega
  have e2 : ∀ i ∈ Finset.range x.len, ∑ j ∈ Finset.range y.len,
      cs.getD (i + j) 0 * (x.den ρ i * y.den ρ j) =
      ((ts.filter fun t => t.2.1.1 - x.first = i).map fun t =>
        t.1 * y.den ρ (t.2.2.1 - y.first)).sum * x.den ρ i := by
    intro i hi
    rw [← sum_groups y.len (fun t => t.2.2.1 - y.first) (·.1) (y.den ρ) _ fun t ht =>
      (has_spec (hy t (List.mem_filter.1 ht).1)).2.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [e i hi j hj]; ring
  rw [Finset.sum_congr rfl e2, sum_groups x.len (fun t => t.2.1.1 - x.first)
    (fun t => t.1 * y.den ρ (t.2.2.1 - y.first)) (x.den ρ) ts fun t ht =>
      (has_spec (hx t ht)).2.2]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Limbs.den, sx, sy, has_read (hx t ht), has_read (hy t ht), Option.getD_none, add_zero]
  ring

/-- **A sum as a leaf has the value of the sum.** -/
theorem matchSum_den {ρ : Read → F} {bs : List (Limbs F)} {e : NExpr} {d : DExpr F}
    (h : matchSum bs e = some d) : d.den ρ = valN ρ e := by
  unfold matchSum at h
  obtain ⟨ts, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [← sumTerms_den h1]
  split at h
  · next ls h2 =>
      rw [matchLinear_den h]
      refine sum_of_forall₂ (mapM_some h2) fun t l h => ?_
      cases t <;> cases h; rfl
  · obtain ⟨ls, h2, h⟩ := Option.bind_eq_some_iff.1 h
    rw [matchPairs_den h]
    refine sum_of_forall₂ (mapM_some h2) fun t l h => ?_
    cases t <;> cases h; rfl

/-! ### The pass -/

/-- **The recognizer preserves the value.**

    In words: whatever vectors `bs` are suggested, the expression that `recognize` makes from a
    gate polynomial has the same value as the polynomial, for all values `ρ` of the evaluations and
    challenges. -/
theorem recognize_den (ρ : Read → F) (bs : List (Limbs F)) (e : NExpr) :
    (recognize bs e).den ρ = valN ρ e := by
  induction e with
  | sum a b iha ihb =>
      rw [recognize]
      cases h : matchSum bs (.sum a b) with
      | none => simp [DExpr.den, iha, ihb, valN]
      | some d => simpa using matchSum_den h
  | neg a iha => simp [recognize, DExpr.den, iha, valN]
  | prod a b iha ihb => simp [recognize, DExpr.den, iha, ihb, valN]
  | scaled a c iha => simp [recognize, DExpr.den, iha, valN]
  | _ => rfl

/-- An expression that is written as `1` has the value 1. -/
theorem isOne_den {ρ : Read → F} {e : DExpr F} (h : e.isOne = true) : e.den ρ = 1 := by
  cases e with
  | const c => simpa [DExpr.isOne, DExpr.den] using h
  | one => rfl
  | _ => cases h

/-- **Leaving out the factors 1 preserves the value.** -/
theorem strip_den (ρ : Read → F) (e : DExpr F) : e.strip.den ρ = e.den ρ := by
  induction e with
  | mul a b iha ihb =>
      rw [DExpr.strip]
      split
      · next h => rw [ihb, DExpr.den, isOne_den h, one_mul]
      · split
        · next h => rw [iha, DExpr.den, isOne_den h, mul_one]
        · rw [DExpr.den, iha, ihb, DExpr.den]
  | neg a iha => simp [DExpr.strip, DExpr.den, iha]
  | add a b iha ihb => simp [DExpr.strip, DExpr.den, iha, ihb]
  | _ => rfl

end

end Midfall.Proofs.Quotient.Direct
