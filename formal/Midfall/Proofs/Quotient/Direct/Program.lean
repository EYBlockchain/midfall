import Midfall.Gen.Plan.Direct.Recognize
import Midfall.Proofs.Quotient.Gates

/-!
# Midfall.Proofs.Quotient.Direct.Program: what the program of a constraint system looks like

## Purpose
The direct quotient prints a program: the gate polynomials with some sums as leaves, and the lists
of vectors, tables and constants that they need. This file proves what every such program satisfies,
so that the proofs about the printed code need nothing of how the program was found. Layer: the
quotient compiler (SPEC §7).

## Main definitions
* `DExpr.InBases bs e`: every vector of the expression belongs to the list `bs`.
* `Clean P`: the facts below as one record.

## Main statements
* `mergeSpans_apart`: merged spans have no column in common.
* `bases_nodup`, `bases_ok`: the suggested vectors are different, have at least two columns, and
  have no shift.
* `recognize_inBases`: the pass uses suggested vectors only.
* `clean_program`: **the program of a constraint system is clean.**

## Proof strategy
Merging goes through the sorted spans from left to right. The invariant is that the spans made so
far are apart from each other, and that the last one starts before all spans that are still to come.
The pass takes its vectors from `List.find?` on the suggested ones. The target of a gate is found in
the list of the selectors' columns, so its number is one of a bucket.

## Assumptions
None.

## Not covered
The meaning of the program: `Midfall.Proofs.Quotient.Direct.Recognize`.

## References
PLAN §3, decision 107; ADR 0009; Rust `direct/mod.rs` (`DirectQuotientProgram::build`).
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient Midfall.Proofs Midfall.Proofs.Quotient

/-! ### The spans -/

/-- The first span ends before the second one starts, or they are at different rotations in this
    order. -/
def Span.Before (a b : Span) : Prop := a.rot < b.rot ∨ (a.rot = b.rot ∧ a.hi < b.lo)

/-- The order that the merge sorts by, as a statement. -/
theorem Span.le_iff (a b : Span) : a.le b = true ↔
    a.rot < b.rot ∨ (a.rot = b.rot ∧ (a.lo < b.lo ∨ (a.lo = b.lo ∧ a.hi ≤ b.hi))) := by
  simp [Span.le]

/-- A span with a first column that is not after the last one is not before itself. -/
theorem Span.Before.ne {a b : Span} (h : a.Before b) (hb : b.lo ≤ b.hi) : a ≠ b := by
  rintro rfl
  rcases h with h | h
  · exact absurd h (lt_irrefl _)
  · omega

/-- One step of the merge, on the list of the spans so far, the last one first. -/
def mergeStep (acc : List Span) (s : Span) : List Span :=
  match acc with
  | l :: acc => if l.rot = s.rot ∧ s.lo ≤ l.hi then { l with hi := max l.hi s.hi } :: acc
      else s :: l :: acc
  | [] => [s]

/-- **The invariant of the merge**: the spans so far are apart, each has a column, and the last one
    does not start after any span of `rest`. -/
structure MergeInv (acc rest : List Span) : Prop where
  /-- The spans so far are apart, the last one first. -/
  apart : acc.Pairwise fun a b => b.Before a
  /-- Each has a column. -/
  full : ∀ a ∈ acc, a.lo ≤ a.hi
  /-- The last one starts first. -/
  first : ∀ a ∈ acc.head?, ∀ s ∈ rest, a.rot < s.rot ∨ (a.rot = s.rot ∧ a.lo ≤ s.lo)

/-- **The step keeps the invariant**, if the rest is sorted. -/
theorem MergeInv.step {acc rest : List Span} {s : Span} (h : MergeInv acc (s :: rest))
    (hs : s.lo ≤ s.hi) (sorted : ∀ t ∈ rest, s.le t = true) : MergeInv (mergeStep acc s) rest := by
  have after : ∀ t ∈ rest, s.rot < t.rot ∨ (s.rot = t.rot ∧ s.lo ≤ t.lo) := fun t ht => by
    have := (Span.le_iff s t).1 (sorted t ht); omega
  cases acc with
  | nil => exact ⟨by simp [mergeStep], by simpa [mergeStep] using hs,
      by simpa [mergeStep] using after⟩
  | cons l acc =>
      have h1 := List.pairwise_cons.1 h.apart
      have hl := h.first l (by simp) s (by simp)
      have hf := h.full l (by simp)
      by_cases hm : l.rot = s.rot ∧ s.lo ≤ l.hi
      · rw [mergeStep, ite_eq_left hm]
        refine ⟨List.pairwise_cons.2 ⟨fun b hb => h1.1 b hb, h1.2⟩, ?_, ?_⟩
        · simp only [List.forall_mem_cons]
          exact ⟨hf.trans (le_max_left _ _), fun a ha => h.full a (by simp [ha])⟩
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
          exact fun t ht => h.first l (by simp) t (by simp [ht])
      · rw [mergeStep, ite_eq_right hm]
        have hb : l.Before s := by unfold Span.Before; omega
        refine ⟨List.pairwise_cons.2 ⟨?_, h.apart⟩, ?_, by simpa using after⟩
        · simp only [List.forall_mem_cons]
          refine ⟨hb, fun b hb' => ?_⟩
          have := h1.1 b hb'
          unfold Span.Before at this hb ⊢; omega
        · simp only [List.forall_mem_cons]
          exact ⟨hs, hf, fun a ha => h.full a (by simp [ha])⟩

/-- **Merged spans are apart**, and each has a column. -/
theorem mergeSpans_apart {ss : List Span} (h : ∀ s ∈ ss, s.lo ≤ s.hi) :
    (mergeSpans ss).Pairwise Span.Before ∧ ∀ s ∈ mergeSpans ss, s.lo ≤ s.hi := by
  have key : ∀ (rest acc : List Span), MergeInv acc rest → (∀ s ∈ rest, s.lo ≤ s.hi) →
      rest.Pairwise (fun a b => a.le b = true) → MergeInv (rest.foldl mergeStep acc) [] := by
    intro rest
    induction rest with
    | nil => exact fun acc h _ _ => h
    | cons s rest ih =>
        intro acc h hs hp
        have hp := List.pairwise_cons.1 hp
        exact ih _ (h.step (hs s (by simp)) hp.1) (fun t ht => hs t (by simp [ht])) hp.2
  have sorted : (ss.mergeSort Span.le).Pairwise fun a b => a.le b = true :=
    List.pairwise_mergeSort (fun a b c => by simp only [Span.le_iff]; omega)
      (fun a b => by
        rw [Bool.or_eq_true]; simp only [Span.le_iff]; omega) ss
  have inv := key (ss.mergeSort Span.le) [] ⟨by simp, by simp, by simp⟩
    (fun s hs => h s (List.mem_mergeSort.1 hs)) sorted
  exact ⟨List.pairwise_reverse.2 inv.apart, fun s hs => inv.full s (List.mem_reverse.1 hs)⟩

/-- Merged spans are different. -/
theorem mergeSpans_nodup {ss : List Span} (h : ∀ s ∈ ss, s.lo ≤ s.hi) : (mergeSpans ss).Nodup :=
  List.Pairwise.imp_of_mem (fun _ hb h' => h'.ne ((mergeSpans_apart h).2 _ hb))
    (mergeSpans_apart h).1

/-! ### The suggested vectors -/

section
variable {F : Type} [CommRing F] [DecidableEq F]

/-- The span of some columns has a column. -/
theorem spanOf_full {cs : List (Nat × Int)} {s : Span} (h : spanOf cs = some s) : s.lo ≤ s.hi := by
  cases cs with
  | nil => cases h
  | cons c cs =>
      simp only [spanOf] at h
      split at h
      · obtain rfl := Option.some.inj h
        have lo : ∀ (l : List (Nat × Int)) (a : Nat), l.foldl (fun m x => min m x.1) a ≤ a := by
          intro l; induction l with
          | nil => exact fun a => le_rfl
          | cons x l ih => exact fun a => (ih _).trans (min_le_left _ _)
        have hi : ∀ (l : List (Nat × Int)) (a : Nat), a ≤ l.foldl (fun m x => max m x.1) a := by
          intro l; induction l with
          | nil => exact fun a => le_rfl
          | cons x l ih => exact fun a => (le_max_left _ _).trans (ih _)
        exact (lo cs c.1).trans (hi cs c.1)
      · cases h

omit [DecidableEq F] in
/-- Every span that a polynomial suggests has a column. -/
theorem suggested_full (e : NExpr) :
    (∀ s ∈ (suggested F e).1, s.lo ≤ s.hi) ∧ ∀ s ∈ (suggested F e).2, s.lo ≤ s.hi := by
  induction e with
  | sum a b iha ihb =>
      simp only [suggested]
      split
      · next s hs =>
          refine ⟨?_, by simp⟩
          simp only [pairSpans, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hs
          obtain ⟨cs, -, x, hx, y, hy, rfl⟩ := hs
          simp [spanOf_full hx, spanOf_full hy]
      · next s _ hs =>
          refine ⟨by simp, ?_⟩
          simp only [linearSpan, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
          obtain ⟨cs, -, hx⟩ := hs
          simp [spanOf_full hx]
      · simp only [List.forall_mem_append]
        exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
  | prod a b iha ihb =>
      simp only [suggested, List.forall_mem_append]
      exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
  | neg a ih | scaled a _ ih => simpa only [suggested] using ih
  | _ => simp [suggested]

/-- The vector of a span. -/
theorem bases_ok {queried : Nat → Int → Bool} {es : List NExpr} :
    ∀ v ∈ bases F queried es, v.shift = none ∧ 2 ≤ v.len := by
  intro v hv
  simp only [bases, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨s, ⟨-, h, -⟩, rfl⟩ := hv
  exact ⟨rfl, by simp only; omega⟩

/-- **The suggested vectors are different from each other.** -/
theorem bases_nodup {queried : Nat → Int → Bool} {es : List NExpr} :
    (bases F queried es).Nodup := by
  -- Strategy: the merged spans of each kind are different; a span of the second kind that is kept
  -- has no column in common with one of the first; and a span is known from its vector.
  have h1 : ∀ s ∈ (es.map (suggested F)).flatMap (·.1), s.lo ≤ s.hi := by
    simp only [List.mem_flatMap, List.mem_map]
    rintro s ⟨_, ⟨e, -, rfl⟩, hs⟩; exact (suggested_full e).1 s hs
  have h2 : ∀ s ∈ (es.map (suggested F)).flatMap (·.2), s.lo ≤ s.hi := by
    simp only [List.mem_flatMap, List.mem_map]
    rintro s ⟨_, ⟨e, -, rfl⟩, hs⟩; exact (suggested_full e).2 s hs
  unfold bases
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ ((List.mergeSort_perm _ _).nodup_iff.2 ?_))
  · intro a ha b hb h
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    simp only [Limbs.mk.injEq] at h
    cases a; cases b
    simp only at h ha hb
    simp only [Span.mk.injEq]; omega
  · refine List.nodup_append'.2 ⟨mergeSpans_nodup h1, (mergeSpans_nodup h2).filter _, ?_⟩
    intro s hs hs'
    have := (List.mem_filter.1 hs').2
    have := List.all_eq_true.1 this s hs
    have := (mergeSpans_apart h1).2 s hs
    simp_all
    omega

/-! ### The pass -/

/-- **Every vector of the expression belongs to `bs`**: those of the sums without their shifts. -/
def DExpr.InBases (bs : List (Limbs F)) (e : DExpr F) : Prop :=
  (∀ v ∈ e.sumVecs, v.base ∈ bs) ∧ ∀ t ∈ e.tables, t.1 ∈ bs ∧ t.2 ∈ bs

omit [CommRing F] [DecidableEq F] in
/-- The vector that is found is one of the list, and has no shift. -/
theorem findVec_mem {bs : List (Limbs F)} {cs : List (Nat × Int)} {v : Limbs F}
    (h : findVec bs cs = some v) : v ∈ bs ∧ v.shift = none ∧ ∀ c ∈ cs, v.has c = true := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h2
  exact ⟨h1, h2.1, h2.2⟩

/-- A leaf for a sum uses vectors of the list. -/
theorem matchSum_inBases {bs : List (Limbs F)} {e : NExpr} {d : DExpr F}
    (h : matchSum bs e = some d) : d.InBases bs := by
  simp only [matchSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ts, -, h⟩ := h
  split at h
  · simp only [matchLinear, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, -, v, hv, _, -, rfl⟩ := h
    obtain ⟨h1, h2, -⟩ := findVec_mem hv
    have : ∀ s : Option F, Limbs.base (F := F) { v with shift := s } = v := fun s => by
      cases v; cases h2; rfl
    exact ⟨by simpa [DExpr.sumVecs, this] using h1, by simp [DExpr.tables]⟩
  · simp only [Option.bind_eq_some_iff, matchPairs, Option.bind_eq_bind, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, x, hx, y, hy, _, -, _, -, rfl⟩ := h
    exact ⟨by simp [DExpr.sumVecs], by simp [DExpr.tables, (findVec_mem hx).1, (findVec_mem hy).1]⟩

/-- **The pass uses vectors of the list only.** -/
theorem recognize_inBases (bs : List (Limbs F)) (e : NExpr) : (recognize bs e).InBases bs := by
  induction e with
  | sum a b iha ihb =>
      simp only [recognize]
      cases h : matchSum bs (.sum a b) with
      | some d => exact matchSum_inBases h
      | none =>
          simp only [Option.getD_none, DExpr.InBases, DExpr.sumVecs, DExpr.tables,
            List.forall_mem_append]
          exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
  | prod a b iha ihb =>
      simp only [recognize, DExpr.InBases, DExpr.sumVecs, DExpr.tables, List.forall_mem_append]
      exact ⟨⟨iha.1, ihb.1⟩, iha.2, ihb.2⟩
  | neg a ih => exact ih
  | scaled a _ ih =>
      simpa [recognize, DExpr.InBases, DExpr.sumVecs, DExpr.tables] using ih
  | _ => simp [recognize, DExpr.InBases, DExpr.sumVecs, DExpr.tables]

end

/-! ### The program -/

/-- **What every program satisfies.** -/
structure Clean {F : Type} [DecidableEq F] (P : DProgram F) : Prop where
  /-- The vectors are different. -/
  nodup : P.bases.Nodup
  /-- A vector of the list has no shift and at least two columns. -/
  base : ∀ v ∈ P.bases, v.shift = none ∧ 2 ≤ v.len
  /-- The gates use vectors of the list. -/
  vecs : ∀ g ∈ P.gates, (∀ v ∈ g.expr.sumVecs, v.base ∈ P.bases) ∧
    ∀ t ∈ g.expr.tables, t.1 ∈ P.bases ∧ t.2 ∈ P.bases
  /-- The bucket of an identity is one of the buckets. -/
  target : ∀ g ∈ P.gates, ∀ s, g.target = .sel s → s < P.cols.length

/-- **The program of a constraint system is clean.** -/
theorem clean_program {p : ℕ} {cs : ConstraintSystem (Fr p)} {L : QLayout} {deg : Nat}
    {P : DProgram (Fr p)} (h : program cs L deg = .ok P) : Clean P := by
  obtain ⟨gs, hgs, h⟩ := bind_ok h
  obtain ⟨n, -, h⟩ := bind_ok h
  cases h
  constructor <;> dsimp only
  · exact bases_nodup
  · exact bases_ok
  · simp only [List.forall_mem_map]
    exact fun g _ => recognize_inBases _ _
  · simp only [List.forall_mem_map]
    intro g hg s hs
    obtain ⟨gss, hgss, hgs⟩ := bind_ok hgs
    cases hgs
    obtain ⟨l, hl, hg⟩ := List.mem_flatten.1 hg
    obtain ⟨g', -, hl'⟩ := forall₂_mem (mapM_ok hgss) l hl
    obtain ⟨t, ht, hl'⟩ := bind_ok hl'
    obtain ⟨e, -, he⟩ := forall₂_mem (mapM_ok hl') g hg
    obtain ⟨n, -, he⟩ := bind_ok he
    cases he
    exact (targetOf_key ht).2 s hs

end Midfall.Gen.Direct
