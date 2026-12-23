import Extracted
import Equivalence.Same
import Equivalence.Rules
import Equivalence.Expressions
import Midfall.Reference.Exec.Circuit
import Midfall.Reference.Exec.Trash

/-!
# The expression evaluator: the extracted `evaluate_field` is the Reference's `Expression.evaluate`

`Expression::evaluate_field` of `proofs/src/plonk/circuit.rs` (914-947 of the patched crate; patch 03 wrote
it as the closure-free instance of `Expression::evaluate` that the verifier calls), as Aeneas translated it,
against `Expression.evaluate` of `Midfall/Reference/Exec/Circuit.lean` run with the verifier's closures. The
verifier evaluates expressions in three places, each with its own copy of the closures in the Reference
(they differ only in the panic sites): the gates (`Expression.verifierCallbacks`, `plonk/mod.rs:530-541`),
the trash argument (`Trash.evalCallbacks`, `trash.rs:67-80`) and the lookup argument. The theorem here takes
any record of closures of that shape (`EvalShape`), and the first two are shown to have it (decision 134 of
`docs/PLAN.md`).

**What the theorem assumes.** The field (`FieldAs`, decision 131 of `docs/PLAN.md`); the expressions related
(`RelExpr`: the same tree, with related constants and the same query and challenge indices); the evaluation
vectors related item by item.

**What it gives.** Both evaluate to related field elements, or both fail: where the Reference panics (a
selector, a query with no index, an index past its vector), Rust panics too.

**Axioms.** Lean's three: the evaluator calls no untranslated function.

**Proof strategy.** Induction on Rust's expression, the Reference's taken apart alongside. A leaf reads its
vector at the query's index (`leaf_same`): both have the element or neither does. A node evaluates its
operands left to right in both, so a failure of the left operand is the failure of both, and then combines
them with the field's operation, which `FieldAs` makes the Reference's.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (Expression Fault TrashArgument)

/-! ## The relations -/

/-- A query index of Rust against the Reference's: both absent, or both present with the same value. -/
def RelIdx (i : Option Usize) (i' : Option Nat) : Prop := Option.Rel (fun (a : Usize) b => a.val = b) i i'

/-- **An expression of Rust against the Reference's**: the same tree, with related constants and scaling
    factors, the same query index for each query, and the same index for each challenge. It relates only
    what the evaluation reads: a query's column, rotation and phase and a selector's fields are left
    free, so the theorems hold for any of them. A relation that also ties those is stronger and implies
    this one. -/
def RelExpr {F : Type} {p : ℕ} (RF : F → Midfall.Fr p → Prop) :
    Extracted.plonk.circuit.Expression F → Expression (Midfall.Fr p) → Prop
  | .Constant c, .constant c' => RF c c'
  | .Selector _, .selector _ => True
  | .Fixed q, .fixed q' => RelIdx q.index q'.index
  | .Advice q, .advice q' => RelIdx q.index q'.index
  | .Instance q, .instance q' => RelIdx q.index q'.index
  | .Challenge c, .challenge c' => c.index.val = c'.index
  | .Negated a, .negated a' => RelExpr RF a a'
  | .Sum a b, .sum a' b' => RelExpr RF a a' ∧ RelExpr RF b b'
  | .Product a b, .product a' b' => RelExpr RF a a' ∧ RelExpr RF b b'
  | .Scaled a f, .scaled a' f' => RelExpr RF a a' ∧ RF f f'
  | _, _ => False

/-! ## The shape of the verifier's closures -/

/-- What the Reference reads at an optional index: the element, if the index is there and in range. -/
def readAt {β : Type} (xs : Array β) (i : Option Nat) : Option β := i.bind (xs[·]?)

/-- A leaf closure's result against what it reads: the element where there is one, an error where not. -/
def LeafAs {β : Type} (y : Except Fault β) : Option β → Prop
  | some v => y = .ok v
  | none => ∃ e, y = .error e

/-- **The shape of the verifier's closures** for `Expression.evaluate`: a constant is itself, a selector
    is an error, a fixed, advice or instance query reads its vector at its index, a challenge reads the
    challenges at its index, and the four nodes apply the field's operation to their operands' values,
    the left operand first, an error of either being the result. The error messages are left free: the
    three copies of the closures in the Reference differ only there. -/
structure EvalShape {p : ℕ} [Fact (Nat.Prime p)]
    (cb : Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p)))
    (adv fix inst ch : Array (Midfall.Fr p)) : Prop where
  constant : ∀ c, cb.constant c = .ok c
  selector : ∀ s, ∃ e, cb.selectorColumn s = .error e
  fixed : ∀ q, LeafAs (cb.fixedColumn q) (readAt fix q.index)
  advice : ∀ q, LeafAs (cb.adviceColumn q) (readAt adv q.index)
  inst : ∀ q, LeafAs (cb.instanceColumn q) (readAt inst q.index)
  challenge : ∀ c, LeafAs (cb.challenge c) ch[c.index]?
  negated : ∀ a, cb.negated a = (do let x ← a; pure (-x))
  sum : ∀ a b, cb.sum a b = (do let x ← a; let y ← b; pure (x + y))
  product : ∀ a b, cb.product a b = (do let x ← a; let y ← b; pure (x * y))
  scaled : ∀ a f, cb.scaled a f = (do let x ← a; pure (x * f))

section Shapes

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The gates' closures (`plonk/mod.rs:530-541`) have the shape. Proof: each field by cases on the index
    and on the operands. -/
theorem verifierCallbacks_shape (adv fix inst ch : Array (Midfall.Fr p)) :
    EvalShape (Expression.verifierCallbacks adv fix inst ch) adv fix inst ch where
  constant _ := rfl
  selector _ := ⟨_, rfl⟩
  fixed q := by
    simp only [Expression.verifierCallbacks, Midfall.Halo2.queryEvalsAt, readAt]
    rcases q.index with _ | i
    · exact ⟨_, rfl⟩
    · simp only [Option.bind_some]; rcases fix[i]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  advice q := by
    simp only [Expression.verifierCallbacks, Midfall.Halo2.queryEvalsAt, readAt]
    rcases q.index with _ | i
    · exact ⟨_, rfl⟩
    · simp only [Option.bind_some]; rcases adv[i]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  inst q := by
    simp only [Expression.verifierCallbacks, Midfall.Halo2.queryEvalsAt, readAt]
    rcases q.index with _ | i
    · exact ⟨_, rfl⟩
    · simp only [Option.bind_some]; rcases inst[i]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  challenge c := by
    simp only [Expression.verifierCallbacks]
    rcases ch[c.index]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  negated a := by rcases a with _ | _ <;> rfl
  sum a b := by rcases a with _ | _ <;> rcases b with _ | _ <;> rfl
  product a b := by rcases a with _ | _ <;> rcases b with _ | _ <;> rfl
  scaled a f := by rcases a with _ | _ <;> rfl

/-- The trash argument's closures (`trash.rs:67-80`) have the shape. Proof: as `verifierCallbacks_shape`;
    the four nodes are written with `do` in the Reference, as in the shape. -/
theorem trash_evalCallbacks_shape (adv fix inst ch : Array (Midfall.Fr p)) :
    EvalShape (Midfall.Halo2.Trash.evalCallbacks adv fix inst ch) adv fix inst ch where
  constant _ := rfl
  selector _ := ⟨_, rfl⟩
  fixed q := by
    simp only [Midfall.Halo2.Trash.evalCallbacks, Midfall.Halo2.Trash.indexQuery,
      Midfall.Halo2.Trash.atIndex, readAt]
    rcases q.index with _ | i
    · exact ⟨_, rfl⟩
    · simp only [Option.bind_some, except_ok_bind]
      rcases fix[i]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  advice q := by
    simp only [Midfall.Halo2.Trash.evalCallbacks, Midfall.Halo2.Trash.indexQuery,
      Midfall.Halo2.Trash.atIndex, readAt]
    rcases q.index with _ | i
    · exact ⟨_, rfl⟩
    · simp only [Option.bind_some, except_ok_bind]
      rcases adv[i]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  inst q := by
    simp only [Midfall.Halo2.Trash.evalCallbacks, Midfall.Halo2.Trash.indexQuery,
      Midfall.Halo2.Trash.atIndex, readAt]
    rcases q.index with _ | i
    · exact ⟨_, rfl⟩
    · simp only [Option.bind_some, except_ok_bind]
      rcases inst[i]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  challenge c := by
    simp only [Midfall.Halo2.Trash.evalCallbacks, Midfall.Halo2.Trash.atIndex]
    rcases ch[c.index]? with _ | v <;> exact (by first | rfl | exact ⟨_, rfl⟩)
  negated _ := rfl
  sum _ _ := rfl
  product _ _ := rfl
  scaled _ _ := rfl

end Shapes

/-! ## The evaluator -/

/-- `Aeneas.Std.bind` against the Reference's `>>=`: if the first steps agree, and the continuations agree
    on related values, the two agree. -/
theorem SameV.std_bind {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {x : Result α}
    {y : Except Fault β} {f : α → Result γ} {g : β → Except Fault δ} (h : SameV R1 x y)
    (hk : ∀ a b, R1 a b → SameV R2 (f a) (g b)) : SameV R2 (Aeneas.Std.bind x f) (y >>= g) := by
  match y, h with
  | .ok b, ⟨a, hx, hR⟩ => rw [hx, bind_ok]; exact hk a b hR
  | .error e, ⟨e', hx⟩ => rw [hx, bind_fail]; exact ⟨e', rfl⟩

/-- `Aeneas.Std.bind` taken apart on the left (`(x >>= f) >>= K`) against the Reference's `y >>= g`: the
    first steps agree, and the rest on related values. -/
theorem SameV.std_bind_bind {α β γ δ ε : Type} {R1 : α → β → Prop} {R : δ → ε → Prop} {x : Result α}
    {y : Except Fault β} {f : α → Result γ} {K : γ → Result δ} {g : β → Except Fault ε}
    (h : SameV R1 x y) (hk : ∀ a b, R1 a b → SameV R (Aeneas.Std.bind (f a) K) (g b)) :
    SameV R (Aeneas.Std.bind (Aeneas.Std.bind x f) K) (y >>= g) := by
  rw [Std.bind_assoc]
  exact SameV.std_bind h hk

/-- A value of Rust's field operation against the Reference's `pure`: what `FieldAs` gives, as `SameV`. -/
theorem SameV.of_ok {α β : Type} {R : α → β → Prop} {x : Result α} {b : β}
    (h : ∃ a, x = .ok a ∧ R a b) : SameV R x (pure b) := h

variable {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)]

/-- **A leaf: reading a vector at a query's index.** Rust's `evals[query.index.unwrap()]` against a
    Reference closure of the shape: both give related elements, or Rust fails where the Reference has an
    error. Proof: by cases on the index (absent: both fail) and on its range (`index_same`). -/
theorem leaf_same {RF : F → Midfall.Fr p → Prop} {s : Slice F} {xs : Array (Midfall.Fr p)}
    (h : List.Forall₂ RF s.val xs.toList) {i : Option Usize} {i' : Option Nat} (hi : RelIdx i i')
    {y : Except Fault (Midfall.Fr p)} (hy : LeafAs y (readAt xs i')) :
    SameV RF (Aeneas.Std.bind (core.option.Option.unwrap i) (fun j => Slice.index_usize s j)) y := by
  cases hi with
  | none =>
    obtain ⟨e, he⟩ := hy
    subst he
    exact ⟨Error.panic, by simp [core.option.Option.unwrap, Result.ofOption]⟩
  | some hab =>
    rename_i a b
    simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
    have hs := index_same h hab ""
    simp only [readAt, Option.bind_some] at hy
    unfold Midfall.Halo2.Permutation.atIndex at hs
    revert hs hy
    cases xs[b]? with
    | none => rintro ⟨e, rfl⟩ hs; exact hs
    | some v => rintro rfl hs; exact hs

/-- **`evaluate_field` is the Reference's `Expression.evaluate`**, with any closures of the verifier's shape.
    For related expressions and related evaluation vectors, both give related field elements, or Rust fails
    where the Reference has an error (a selector, a query without an index or past its vector, a challenge
    past the challenges).

    Hypotheses: the field (`FieldAs`); the closures `cb` of the shape (`EvalShape`), on vectors related item
    by item to Rust's.

    Proof: induction on Rust's expression, the Reference's taken apart alongside (a different constructor
    is excluded by `RelExpr`). A leaf is `leaf_same`, or the constant itself, or the selector's failure. A
    node evaluates the left operand, then the right, in both (`SameV.std_bind`), and combines the values
    with the field's operation, which `FieldAs` makes the Reference's. -/
theorem evaluate_field_same (pf : Extracted.ff.PrimeField F Repr) (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    {cb : Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p))}
    {adv' fix' inst' ch' : Array (Midfall.Fr p)} (hcb : EvalShape cb adv' fix' inst' ch')
    {adv fix inst ch : Slice F}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList) :
    ∀ (e : Extracted.plonk.circuit.Expression F) (e' : Expression (Midfall.Fr p)), RelExpr RF e e' →
      SameV RF (Extracted.plonk.circuit.Expression.evaluate_field pf.FieldInst e fix adv inst ch)
        (Expression.evaluate cb e') := by
  intro e
  induction e with
  | Constant c =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    simp only [Expression.evaluate, hcb.constant]
    exact ⟨c, rfl, he⟩
  | Selector s =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    rename_i s'
    obtain ⟨err, herr⟩ := hcb.selector s'
    simp only [Expression.evaluate, herr]
    exact ⟨_, rfl⟩
  | Fixed q =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    exact leaf_same hfix he (hcb.fixed _)
  | Advice q =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    exact leaf_same hadv he (hcb.advice _)
  | Instance q =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    exact leaf_same hinst he (hcb.inst _)
  | Challenge c =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rename_i c'
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    simp only [Expression.evaluate, Extracted.plonk.circuit.Challenge.impl.index, bind_ok]
    have hs := index_same hch he ""
    have hy := hcb.challenge c'
    unfold Midfall.Halo2.Permutation.atIndex at hs
    revert hs hy
    cases ch'[c'.index]? with
    | none => rintro hs ⟨e, he'⟩; rw [he']; exact hs
    | some v => rintro hs he'; rw [he']; exact hs
  | Negated a ih =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rename_i a'
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    simp only [Expression.evaluate, hcb.negated]
    exact SameV.std_bind (ih a' he) fun x x' hx => SameV.of_ok (hF.neg hx)
  | Sum a b iha ihb =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rename_i a' b'
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    simp only [Expression.evaluate, hcb.sum]
    exact SameV.std_bind (iha a' he.1) fun x x' hx =>
      SameV.std_bind (ihb b' he.2) fun y y' hy => SameV.of_ok (hF.add hx hy)
  | Product a b iha ihb =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rename_i a' b'
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    simp only [Expression.evaluate, hcb.product]
    exact SameV.std_bind (iha a' he.1) fun x x' hx =>
      SameV.std_bind (ihb b' he.2) fun y y' hy => SameV.of_ok (hF.mul hx hy)
  | Scaled a f ih =>
    intro e' he
    cases e' <;> simp only [RelExpr] at he
    rename_i a' f'
    rw [Extracted.plonk.circuit.Expression.evaluate_field]
    simp only [Expression.evaluate, hcb.scaled]
    exact SameV.std_bind (ih a' he.1) fun x x' hx => SameV.of_ok (hF.mul hx he.2)

end Midfall.Extraction
