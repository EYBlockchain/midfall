import Midfall.Gen.Plan.Quotient.Affine
import Midfall.Proofs.Lists
import Mathlib.Tactic.Ring

/-!
# Midfall.Proofs.Quotient.Affine: flattening and grouping keep the value

## Purpose
The lemmas about `Midfall/Gen/Plan/Quotient/Affine.lean`: an expression has the value of its flat
form, a product the value of its factors, and grouping, dropping zeros and sorting keep the value of
a linear combination. For every one of them a second fact is needed: *the addresses in the result
are addresses of the expression*. It gives the static conditions of the interpreter, which look at
operands and not at values. Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `QExpr.AllMem`: a property of every memory operand of an expression.
* `Keys`: a property of every key of a linear combination.
* `Takes`: what a test does with a term. `wordV`, `prodV`: the values of words and products.

## Main statements
* `tidy_den`, `tidy_keys`: the normal form.
* `walk_den`, `affine_den`, `sumOnly_den`, `walk_mem`: the flattening.
* `factors_val`, `factors_mem`: products. `memTerm_takes`, `memPair_takes`: the two frequent forms.
* `others_den`: the terms a test takes, and the others.

## Proof strategy
Inductions on the list or on the expression, one per definition. The value of the keys is arbitrary
in the lemmas on lists; it is the value of an expression, of a word, or of a product of two words
where they are used.

## Assumptions
None.

## References
SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2, file 2.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Gen.Quotient

variable {p : ℕ} {κ : Type}

/-! ### Properties of operands and keys -/

/-- `P` holds for every memory operand of the expression. -/
def _root_.Midfall.Gen.Quotient.QExpr.AllMem {F : Type} (P : QMem → Prop) :
    QExpr F → Prop
  | .const _ => True
  | .mem m => P m
  | .add a b => a.AllMem P ∧ b.AllMem P
  | .mul a b => a.AllMem P ∧ b.AllMem P
  | .neg a => a.AllMem P

/-- A weaker property holds too. -/
theorem _root_.Midfall.Gen.Quotient.QExpr.AllMem.mono {F : Type} {P Q : QMem → Prop}
    (h : ∀ m, P m → Q m) {e : QExpr F} (he : e.AllMem P) : e.AllMem Q := by
  induction e with
  | const _ => trivial
  | mem m => exact h m he
  | add _ _ iha ihb | mul _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | neg _ ih => exact ih he

/-- `P` holds for every key of the combination. -/
def Keys (P : κ → Prop) (l : Lin p κ) : Prop := ∀ t ∈ l, P t.2

/-! ### Linear combinations -/

/-- The value of a combination with one more term. -/
theorem linDen_cons (v : κ → Fr p) (t : Fr p × κ) (l : Lin p κ) :
    linDen v (t :: l) = t.1 * v t.2 + linDen v l := by simp [linDen]

/-- The value of two combinations together. -/
theorem linDen_append (v : κ → Fr p) (l m : Lin p κ) :
    linDen v (l ++ m) = linDen v l + linDen v m := by simp [linDen]

/-- Adding a term adds its value. -/
theorem addTerm_den [DecidableEq κ] (v : κ → Fr p) (c : Fr p) (k : κ) (l : Lin p κ) :
    linDen v (addTerm c k l) = linDen v l + c * v k := by
  induction l with
  | nil => simp [addTerm, linDen]
  | cons t l ih =>
    unfold addTerm; split
    · next h => subst h; simp only [linDen_cons]; ring
    · simp only [linDen_cons, ih]; ring

/-- Adding a term adds at most its key. -/
theorem addTerm_keys [DecidableEq κ] {P : κ → Prop} {c : Fr p} {k : κ} {l : Lin p κ}
    (h : Keys P l) (hk : P k) : Keys P (addTerm c k l) := by
  induction l with
  | nil => simpa [Keys, addTerm] using hk
  | cons t l ih =>
    simp only [Keys, List.forall_mem_cons] at h ih ⊢
    unfold addTerm; split
    · exact List.forall_mem_cons.2 h
    · exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩

/-- Dropping the zeros keeps the value. -/
theorem nonzero_den (v : κ → Fr p) (l : Lin p κ) : linDen v (nonzero l) = linDen v l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    unfold nonzero at ih ⊢
    rw [List.filter_cons]
    split
    · rw [linDen_cons, ih, linDen_cons]
    · next h => rw [ih, linDen_cons]; simp at h; simp [h]

/-- Dropping the zeros adds no key. -/
theorem nonzero_keys {P : κ → Prop} {l : Lin p κ} (h : Keys P l) : Keys P (nonzero l) :=
  fun t ht => h t (List.mem_of_mem_filter ht)

/-- **The normal form has the same value.** -/
theorem tidy_den [DecidableEq κ] (v : κ → Fr p) (le : κ → κ → Bool) (l : Lin p κ) :
    linDen v (tidy le l) = linDen v l := by
  -- Strategy: sorting permutes; dropping zeros drops zeros; grouping is `addTerm`, term by term.
  have hg : ∀ g : Lin p κ,
      linDen v (l.foldl (fun g t => addTerm t.1 t.2 g) g) = linDen v g + linDen v l := by
    induction l with
    | nil => intro g; simp [linDen]
    | cons t l ih => intro g; rw [List.foldl_cons, ih, addTerm_den, linDen_cons]; ring
  calc linDen v (tidy le l) = linDen v (nonzero (group l)) :=
        ((List.mergeSort_perm _ _).map _).sum_eq
    _ = linDen v l := by rw [nonzero_den, group, hg]; simp [linDen]

/-- **The normal form has no other keys.** -/
theorem tidy_keys [DecidableEq κ] {P : κ → Prop} {le : κ → κ → Bool} {l : Lin p κ}
    (h : Keys P l) : Keys P (tidy le l) := by
  have hg : ∀ g : Lin p κ, Keys P g → Keys P (l.foldl (fun g t => addTerm t.1 t.2 g) g) := by
    induction l with
    | nil => exact fun g hg => hg
    | cons t l ih =>
      simp only [Keys, List.forall_mem_cons] at h
      exact fun g hg => ih h.2 _ (addTerm_keys hg h.1)
  intro t ht
  rw [tidy, sortKeys, List.mem_mergeSort] at ht
  exact nonzero_keys (hg [] fun _ h => by cases h) t ht

/-! ### Flattening -/

/-- **The coefficient times the value is the constants plus the terms.** -/
theorem walk_den (v : QMem → Fr p) : ∀ (e : QExpr (Fr p)) (c : Fr p),
    c * e.den v = (walk e c).1.sum + linDen (QExpr.den v) (walk e c).2 := by
  intro e
  induction e with
  | const w => intro c; unfold walk; split <;> simp_all [linDen, QExpr.den]
  | mem m => intro c; unfold walk; split <;> simp_all [linDen, QExpr.den]
  | neg a ih =>
    intro c; unfold walk; split
    · simp_all [linDen]
    · rw [← ih]; simp [QExpr.den]
  | add a b iha ihb =>
    intro c; unfold walk; split
    · simp_all [linDen]
    · simp only [List.sum_append, linDen_append, QExpr.den, mul_add, iha, ihb]; ring
  | mul a b iha ihb =>
    intro c; unfold walk; split
    · simp_all [linDen]
    · dsimp only
      split
      · next w hw =>
        cases a <;> simp only [constOf, Option.some.injEq, reduceCtorEq] at hw
        subst hw; rw [← ihb]; simp only [QExpr.den]; ring
      · next w _ hw =>
        cases b <;> simp only [constOf, Option.some.injEq, reduceCtorEq] at hw
        subst hw; rw [← iha]; simp only [QExpr.den]; ring
      · simp [linDen]

/-- The terms have the operands of the expression. -/
theorem walk_mem {P : QMem → Prop} : ∀ {e : QExpr (Fr p)} (c : Fr p), e.AllMem P →
    Keys (QExpr.AllMem P) (walk e c).2 := by
  intro e
  induction e with
  | const w => intro c h; unfold walk; split <;> simp [Keys]
  | mem m => intro c h; unfold walk; split <;> simp_all [Keys, QExpr.AllMem]
  | neg a ih => intro c h; unfold walk; split <;> [simp [Keys]; exact ih _ h]
  | add a b iha ihb =>
    intro c h; unfold walk; split
    · simp [Keys]
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      exacts [iha _ h.1 t ht, ihb _ h.2 t ht]
  | mul a b iha ihb =>
    intro c h; unfold walk; split
    · simp [Keys]
    · dsimp only
      split
      · exact ihb _ h.2
      · exact iha _ h.1
      · simpa [Keys] using h

/-- The value of the flat form with the constants added up. -/
theorem affine_den (v : QMem → Fr p) (e : QExpr (Fr p)) (c : Fr p) :
    c * e.den v = (affine e c).1 + linDen (QExpr.den v) (affine e c).2 := walk_den v e c

/-- The value of the flat form without constants. -/
theorem sumOnly_den (v : QMem → Fr p) {e : QExpr (Fr p)} {c : Fr p} {ts : Terms p}
    (h : sumOnly e c = some ts) :
    c * e.den v = linDen (QExpr.den v) ts ∧ ts = (walk e c).2 := by
  unfold sumOnly at h
  split at h <;> cases h
  next h0 =>
  refine ⟨?_, rfl⟩
  rw [walk_den, List.sum_eq_zero (by simpa using h0), zero_add]

/-! ### Products -/

/-- **An expression has the value of its factors.** -/
theorem factors_val (v : QMem → Fr p) : ∀ {e : QExpr (Fr p)} {x : Factors p}, factors e = some x →
    e.den v = x.consts.prod * (x.mems.map fun q => v (.lit q)).prod *
      (x.sums.map (QExpr.den v)).prod := by
  intro e
  induction e with
  | const w => intro x h; cases h; simp [QExpr.den]
  | mem m =>
    intro x h
    cases m with
    | lit q => unfold factors at h; split at h <;> cases h; simp [QExpr.den]
    | token t => cases h
  | neg a _ => intro x h; cases h; simp
  | add a b _ _ => intro x h; cases h; simp
  | mul a b iha ihb =>
    intro x h; unfold factors at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, z, hz, h⟩ := h
    cases h
    simp only [QExpr.den, iha hy, ihb hz, List.map_append, List.prod_append]; ring

/-- An address that a two-byte operand can name, and that has the property `P`. -/
def Short (P : QMem → Prop) (q : Nat) : Prop := q ≤ 65535 ∧ P (.lit q)

/-- The factors have the operands of the expression, and two-byte addresses. -/
theorem factors_mem {P : QMem → Prop} : ∀ {e : QExpr (Fr p)} {x : Factors p}, factors e = some x →
    e.AllMem P → (∀ q ∈ x.mems, Short P q) ∧ ∀ s ∈ x.sums, s.AllMem P := by
  intro e
  induction e with
  | const w => intro x h _; cases h; simp
  | mem m =>
    intro x h hP
    cases m with
    | lit q =>
      unfold factors at h; split at h <;> cases h
      next hq => simpa using ⟨hq, hP⟩
    | token t => cases h
  | neg a _ => intro x h hP; cases h; simpa using hP
  | add a b _ _ => intro x h hP; cases h; simpa using hP
  | mul a b iha ihb =>
    intro x h hP; unfold factors at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, z, hz, h⟩ := h
    cases h
    simp only [List.mem_append]
    exact ⟨fun q hq => hq.elim ((iha hy hP.1).1 q) ((ihb hz hP.2).1 q),
      fun q hq => hq.elim ((iha hy hP.1).2 q) ((ihb hz hP.2).2 q)⟩

/-! ### Terms of one form -/

/-- **What a test does with a term**: when it takes a term, the result has the term's value (the key
    `k` has the value `w k`), and, if the term's operands have the property `P`, its key has the
    property `Q`. -/
def Takes (v : QMem → Fr p) (P : QMem → Prop) (w : κ → Fr p) (Q : κ → Prop)
    (h : Fr p × QExpr (Fr p) → Option (Fr p × κ)) : Prop :=
  ∀ t u, h t = some u → t.1 * t.2.den v = u.1 * w u.2 ∧ (t.2.AllMem P → Q u.2)

/-- The value of the word at an address. -/
abbrev wordV (v : QMem → Fr p) : Nat → Fr p := fun q => v (.lit q)

/-- The value of the product of the words at two addresses. -/
abbrev prodV (v : QMem → Fr p) : Nat × Nat → Fr p := fun q => v (.lit q.1) * v (.lit q.2)

/-- A term that is a scaled word. -/
theorem memTerm_takes (v : QMem → Fr p) (P : QMem → Prop) :
    Takes v P (wordV v) (Short P) (pick memTerm) := by
  intro t u h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold memTerm at ha
  split at ha <;> cases ha
  next hf =>
  refine ⟨?_, fun hm => (factors_mem hf hm).1 _ (List.mem_singleton_self _)⟩
  rw [factors_val v hf]; simp [mul_assoc]

/-- A term that is a scaled product of two words. -/
theorem memPair_takes (v : QMem → Fr p) (P : QMem → Prop) :
    Takes v P (prodV v) (fun q => Short P q.1 ∧ Short P q.2) (pick memPair) := by
  intro t u h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold memPair at ha
  split at ha <;> cases ha
  next hf =>
  refine ⟨?_, fun hm => ⟨(factors_mem hf hm).1 _ (by simp), (factors_mem hf hm).1 _ (by simp)⟩⟩
  rw [factors_val v hf]; simp [mul_assoc]

section
variable {v : QMem → Fr p} {P : QMem → Prop} {w : κ → Fr p} {Q : κ → Prop}
  {h : Fr p × QExpr (Fr p) → Option (Fr p × κ)}

/-- **The value of a list is the value of the terms a test takes plus that of the others.** -/
theorem others_den (hh : Takes v P w Q h) (ts : Terms p) :
    linDen (QExpr.den v) ts = linDen w (ts.filterMap h) + linDen (QExpr.den v) (others h ts) := by
  induction ts with
  | nil => simp [linDen, others]
  | cons t ts ih =>
    unfold others at ih ⊢
    rw [linDen_cons, ih]
    cases e : h t with
    | none => simp [e, linDen_cons]; ring
    | some u =>
      rw [(hh t u e).1]; simp [e, linDen_cons]; ring

/-- The keys of the terms a test takes. -/
theorem filterMap_keys (hh : Takes v P w Q h) {ts : Terms p} (ht : Keys (QExpr.AllMem P) ts) :
    Keys Q (ts.filterMap h) := by
  intro u hu
  obtain ⟨t, ht', e⟩ := List.mem_filterMap.1 hu
  exact (hh t u e).2 (ht t ht')

/-- The others are terms of the list. -/
theorem others_keys {R : QExpr (Fr p) → Prop} {ts : Terms p} (ht : Keys R ts) :
    Keys R (others h ts) := fun t h' => ht t (List.mem_of_mem_filter h')

/-- When the test takes every term, the value is that of what it takes. -/
theorem mapM_den (hh : Takes v P w Q h) : ∀ {ts : Terms p} {us : Lin p κ}, ts.mapM h = some us →
    linDen (QExpr.den v) ts = linDen w us ∧ (Keys (QExpr.AllMem P) ts → Keys Q us) := by
  intro ts
  induction ts with
  | nil => intro us e; cases e; simp [linDen, Keys]
  | cons t ts ih =>
    intro us e
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨u, hu, us, hus, e⟩ := e
    cases e
    obtain ⟨h1, h2⟩ := ih hus
    refine ⟨by rw [linDen_cons, linDen_cons, h1, (hh t u hu).1], fun hk => ?_⟩
    simp only [Keys, List.forall_mem_cons] at hk
    exact List.forall_mem_cons.2 ⟨(hh t u hu).2 hk.1, h2 hk.2⟩

end

end Midfall.Proofs.Quotient
