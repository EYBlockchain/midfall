import Midfall.Gen.Plan.Quotient.Parts
import Midfall.Proofs.Quotient.Lower
import Midfall.Reference.Exec.Verifier

/-!
# Midfall.Proofs.Quotient.Gates: the gate identities are the Reference verifier's

## Purpose
The first pass of the compiler (`gateIds`, `Midfall/Gen/Plan/Quotient/Program.lean`) goes through
the gates of the key and lowers every polynomial. This file compares its result with the part of the
Reference verifier's `partiallyEvaluateIdentities` that evaluates the gates: the same identities in
the same order, with the same values, and with targets that correspond to the Reference's keys.
Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `Target.key`: the column of the selector a bucket belongs to.
* `refGates`: the gates' part of `partiallyEvaluateIdentities`, copied from there.
* `Places`: a property of every address the layout gives.

## Main statements
* `gateIds_ref`: the Reference's gate terms are the keys and the values of the compiler's gate
  identities.
* `lowerN_addrs`, `lower_mem`, `gateIds_sel`: the addresses that a lowered expression reads are
  addresses of the layout, for the emitter and for the bytecode compiler; the buckets exist.

## Proof strategy
Both sides walk the same lists. `Forall₂` says that a walk in `Except` succeeded at every element;
two inductions on it give the Reference's walk.

## Assumptions
None beyond the hypotheses of the theorems.

## References
SPEC §7.4; `Midfall/Reference/Exec/Verifier.lean`, `partiallyEvaluateIdentities` (Rust
`plonk/mod.rs:524-551`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient

/-- A walk that succeeds, succeeds at every element. -/
theorem mapM_ok {ε α β : Type} {f : α → Except ε β} : ∀ {l : List α} {r : List β},
    l.mapM f = .ok r → List.Forall₂ (fun a b => f a = .ok b) l r := by
  intro l
  induction l with
  | nil => intro r h; cases h; exact .nil
  | cons a l ih =>
    intro r h
    rw [List.mapM_cons] at h
    obtain ⟨b, h1, h⟩ := bind_ok h
    obtain ⟨bs, h2, h⟩ := bind_ok h
    cases h
    exact .cons h1 (ih h2)

/-- Every result of a walk comes from an element. -/
theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) : ∀ b ∈ r, ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    refine List.forall_mem_cons.2 ⟨⟨_, by simp, h⟩, fun b hb => ?_⟩
    obtain ⟨a, ha, h⟩ := ih b hb
    exact ⟨a, by simp [ha], h⟩

section
variable {p : ℕ}

/-- **One gate identity comes from one polynomial of one gate.** -/
theorem gateIds_from {cs : ConstraintSystem (Fr p)} {L : QLayout} {gs : List (GateId p)}
    (h : gateIds cs L = .ok gs) : ∀ g ∈ gs, ∃ G ∈ cs.gates.toList, ∃ e ∈ G.polys.toList,
      targetOf (selectorCols cs) G = .ok g.target ∧ lower cs L e = .ok g.expr := by
  obtain ⟨gss, h1, h⟩ := bind_ok h
  cases h
  intro g hg
  obtain ⟨l, hl, hg⟩ := List.mem_flatten.1 hg
  obtain ⟨G, hG, h2⟩ := forall₂_mem (mapM_ok h1) l hl
  obtain ⟨t, h3, h2⟩ := bind_ok h2
  obtain ⟨e, he, h4⟩ := forall₂_mem (mapM_ok h2) g hg
  obtain ⟨x, h5, h4⟩ := bind_ok h4
  cases h4
  refine ⟨G, hG, e, he, h3, ?_⟩
  unfold liftQ Except.mapError at h5
  split at h5 <;> cases h5
  assumption

/-! ### Operands and buckets -/

/-- **`Q` holds for every address the layout gives** for an evaluation or a challenge. -/
structure Places (L : QLayout) (Q : Nat → Prop) : Prop where
  /-- Fixed columns. -/
  fixed : ∀ c r a, L.fixed c r = some a → Q a
  /-- Advice columns. -/
  advice : ∀ c r a, L.advice c r = some a → Q a
  /-- Committed instance columns. -/
  committed : ∀ c r a, L.committed c r = some a → Q a
  /-- Challenges. -/
  challenge : ∀ i a, L.challenge i = some a → Q a

/-- **The addresses a lowered expression reads are addresses of the layout**: every address that
    it reads by number (`NExpr.addrs`) is one that the layout gives for an evaluation or a
    challenge, so it has every property `Q` that those have. -/
theorem lowerN_addrs {cs : ConstraintSystem (Fr p)} {L : QLayout} {Q : Nat → Prop}
    (hL : Places L Q) : ∀ {e : Expression (Fr p)} {n : NExpr}, lowerN cs L e = .ok n →
      ∀ a ∈ n.addrs, Q a := by
  -- Strategy: induction on the expression; the word of a query is at an address of one of the
  -- layout's tables, or is the named word `INSTANCE_EVAL_MPTR`, which has no address here.
  have hw : ∀ {k c rot a}, evalWord cs L k c rot = .ok (some (.at a)) → Q a := by
    intro k c rot a h
    cases k <;> simp only [evalWord] at h
    · split at h <;> cases h
      exact hL.advice _ _ _ ‹_›
    · split at h
      · cases h
      · split at h <;> cases h
        exact hL.fixed _ _ _ ‹_›
    · split at h
      · split at h <;> cases h
        exact hL.committed _ _ _ ‹_›
      · cases h
    · split at h <;> cases h
      exact hL.challenge _ _ ‹_›
  have hq : ∀ {b k c rot} {n : NExpr}, queryN cs L b k c rot = .ok n → ∀ a ∈ n.addrs, Q a := by
    intro b k c rot n h a ha
    obtain ⟨-, ⟨-, rfl⟩ | ⟨w, he, rfl⟩⟩ := queryN_spec h
    · cases ha
    · cases w with
      | «at» w => cases List.mem_singleton.1 ha; exact hw he
      | sym s w => cases ha
  intro e
  induction e with
  | constant c => intro n h; cases h; exact fun _ h => absurd h List.not_mem_nil
  | selector s => intro n h; cases h
  | fixed q | advice q | «instance» q | challenge q => intro n h; exact hq h
  | negated a ih | scaled a c ih =>
    intro n h
    obtain ⟨y, h1, h⟩ := bind_ok h
    cases h; exact (ih h1 : ∀ a ∈ y.addrs, Q a)
  | sum a b iha ihb | product a b iha ihb =>
    intro n h
    obtain ⟨y, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, h⟩ := bind_ok h
    cases h
    intro v hv
    exact (List.mem_append.1 hv).elim (iha h1 v) (ihb h2 v)

/-- With its columns forgotten, an expression reads the addresses it reads. -/
theorem toQ_mem {Q : Nat → Prop} : ∀ {n : NExpr}, (∀ a ∈ n.addrs, Q a) →
    (n.toQ p).AllMem fun | .lit q => Q q | .token _ => True
  | .const _, _ | .selector _, _ | .col _ _ _ (.sym _ _), _ => trivial
  | .col _ _ _ (.at a), h => h a (List.mem_singleton_self a)
  | .neg a, h => toQ_mem (n := a) h
  | .scaled a _, h => ⟨toQ_mem (n := a) h, trivial⟩
  | .sum _ _, h | .prod _ _, h =>
    ⟨toQ_mem fun x hx => h x (List.mem_append_left _ hx),
      toQ_mem fun x hx => h x (List.mem_append_right _ hx)⟩

/-- **The operands of a lowered expression are addresses of the layout**: `lowerN_addrs`, read
    through `lower`. -/
theorem lower_mem {cs : ConstraintSystem (Fr p)} {L : QLayout} {Q : Nat → Prop} (hL : Places L Q)
    {e : Expression (Fr p)} {t : QExpr (Fr p)} (h : lower cs L e = .ok t) :
    t.AllMem fun | .lit q => Q q | .token _ => True := by
  obtain ⟨n, hn, rfl⟩ := lower_eq_ok.1 h
  exact toQ_mem (lowerN_addrs hL hn)

/-- **The column of a target's selector**: the key under which the Reference verifier groups; none
    for the main accumulator. -/
def _root_.Midfall.Gen.Quotient.Target.key (cols : List Nat) : Target → Option Nat
  | .main => none
  | .sel s => cols[s]?

/-- **The target of a gate is its first simple selector**, as the Reference takes it. -/
theorem targetOf_key {cols : List Nat} {g : Gate (Fr p)} {t : Target}
    (h : targetOf cols g = .ok t) :
    (t.key cols = match (g.queriedSelectors.toList.filter fun s => s.isSimple).map fun s => s.index
      with | x :: _ => some x | [] => none) ∧ ∀ s, t = .sel s → s < cols.length := by
  unfold targetOf at h
  rw [← List.head?_filter] at h
  split at h
  · next hf =>
    cases h
    rw [List.head?_eq_none_iff] at hf
    exact ⟨by rw [hf]; rfl, by simp⟩
  · next s hf =>
    split at h <;> cases h
    next i hi =>
    obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.1 hi
    obtain ⟨l, hl'⟩ := List.head?_eq_some_iff.1 hf
    refine ⟨?_, by rintro _ ⟨⟩; exact hl⟩
    rw [hl']
    simp [Target.key, hl, he]

/-- The buckets of the gates exist. -/
theorem gateIds_sel {cs : ConstraintSystem (Fr p)} {L : QLayout} {gs : List (GateId p)}
    (h : gateIds cs L = .ok gs) : ∀ g ∈ gs, ∀ s, g.target = .sel s →
      s < (selectorCols cs).length := by
  intro g hg
  obtain ⟨G, -, -, -, h1, -⟩ := gateIds_from h g hg
  exact (targetOf_key h1).2

/-! ### The Reference's gate terms -/

/-- **The gates' part of the Reference verifier's `partiallyEvaluateIdentities`** (there
    `gateTerms`), word for word: for each polynomial of each gate, the column of the gate's first
    simple selector and the polynomial's value; `cb` are the evaluations. -/
def refGates [Fact (Nat.Prime p)] (cb : Expression.Callbacks (Fr p) (Except Fault (Fr p)))
    (gates : Array (Gate (Fr p))) : Except Fault (Array (Option Nat × Fr p)) :=
  gates.toList.foldlM (init := #[]) fun acc g => do
    let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
    let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
    let simples := sels.map (fun s => s.index)
    let selIdx := match simples with | x :: _ => some x | [] => none
    pure (acc ++ (es.map fun e => (selIdx, e)))

section
variable [Fact (Nat.Prime p)]

/-- The Reference's walk over an array, when every element succeeds. -/
theorem mapExceptArray_ok {α β : Type} {f : α → Except Fault β} {xs : Array α} {ys : List β}
    (h : List.Forall₂ (fun a b => f a = .ok b) xs.toList ys) :
    mapExceptArray f xs = .ok ys.toArray := by
  suffices hg : ∀ (l : List α) (ys : List β) (acc : Array β),
      List.Forall₂ (fun a b => f a = .ok b) l ys →
      mapExceptArray.go f l acc = .ok (acc ++ ys.toArray) by
    simpa [mapExceptArray] using hg _ _ #[] h
  intro l ys acc h
  induction h generalizing acc with
  | nil => simp [mapExceptArray.go]
  | @cons a b l ys h _ ih =>
    rw [mapExceptArray.go, h]
    exact (ih (acc.push b)).trans (by simp)

/-- **The gate identities are the Reference verifier's.**

    In words: when the compiler lowers all gates to the identities `gs`, and every lowered
    polynomial has under `v` the value the Reference's evaluator gives the polynomial (`hv`), then
    the Reference's walk over the gates does not fail, and returns for each identity the column of
    its bucket's selector and its value, in the same order.

    Hypotheses: `h`: the first step of `compile`. `hv`: from `lower_correct`.

    What it does not say: anything about the other families of identities.

    Used by `compile_correct` (`Correct.lean`). -/
theorem gateIds_ref {cs : ConstraintSystem (Fr p)} {L : QLayout} {gs : List (GateId p)}
    (h : gateIds cs L = .ok gs) {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {v : QMem → Fr p}
    (hv : ∀ e x, lower cs L e = .ok x → Expression.evaluate cb e = .ok (x.den v)) :
    refGates cb cs.gates =
      .ok (gs.map fun g => (g.target.key (selectorCols cs), g.expr.den v)).toArray := by
  -- Strategy: induction on the gates, for every start of the Reference's list. In one gate, all
  -- polynomials have the gate's target, whose key is the Reference's.
  obtain ⟨gss, h1, h⟩ := bind_ok h
  cases h
  suffices hg : ∀ (l : List (Gate (Fr p))) (gss : List (List (GateId p)))
      (acc : Array (Option Nat × Fr p)),
      List.Forall₂ (fun g r => gateIdsOf cs L g = .ok r) l gss →
      l.foldlM (init := acc) (fun acc g => do
        let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
        let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
        let simples := sels.map (fun s => s.index)
        let selIdx := match simples with | x :: _ => some x | [] => none
        pure (acc ++ (es.map fun e => (selIdx, e)))) =
      Except.ok (ε := Fault) (acc ++
        (gss.flatten.map fun g => (g.target.key (selectorCols cs), g.expr.den v)).toArray) by
    simpa [refGates] using hg _ _ #[] (mapM_ok h1)
  intro l gss acc h
  induction h generalizing acc with
  | nil => simp; rfl
  | @cons G r l gss h _ ih =>
    obtain ⟨t, h3, h2⟩ := bind_ok h
    have h4 : List.Forall₂ (fun e y => Expression.evaluate cb e = .ok y) G.polys.toList
        (r.map fun g => g.expr.den v) ∧ ∀ g ∈ r, g.target = t := by
      have h7 := mapM_ok h2
      clear h h2
      generalize G.polys.toList = es at h7
      induction h7 with
      | nil => exact ⟨.nil, by simp⟩
      | cons h _ ih =>
        obtain ⟨x, h5, h⟩ := bind_ok h
        cases h
        unfold liftQ Except.mapError at h5
        split at h5 <;> cases h5
        next h5 => exact ⟨.cons (hv _ _ h5) ih.1, List.forall_mem_cons.2 ⟨rfl, ih.2⟩⟩
    rw [List.foldlM_cons, Gate.polynomials, mapExceptArray_ok h4.1]
    refine (ih _).trans ?_
    rw [← (targetOf_key h3).1, List.flatten_cons, List.map_append]
    have h6 : (r.map fun g => (g.target.key (selectorCols cs), g.expr.den v)) =
        (r.map fun g => g.expr.den v).map fun e => (t.key (selectorCols cs), e) := by
      rw [List.map_map]
      exact List.map_congr_left fun g hg => by rw [h4.2 g hg]; rfl
    rw [h6]
    simp

end
end

end Midfall.Proofs.Quotient
