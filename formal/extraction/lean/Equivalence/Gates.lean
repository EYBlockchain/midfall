import Extracted
import Equivalence.Same
import Equivalence.Rules
import Equivalence.Expressions
import Equivalence.Evaluate
import Midfall.Reference.Exec.Verifier

/-!
# The gates: the extracted verifier's gate terms are the Reference's

The first part of the batched identity, the custom gates evaluated at `x`, as Aeneas translated it from the
patched crate, against `partiallyEvaluateIdentities` of `Midfall/Reference/Exec/Verifier.lean`:

| Rust (patched) | Extracted | Reference |
|---|---|---|
| `plonk/mod.rs:662-668`, the loop over the gates | `partially_evaluate_identities_verifier_loop1_loop0` | the gate fold of `partiallyEvaluateIdentities` (`refGateStep`) |
| `plonk/mod.rs:663-667`, the loop over a gate's polynomials | `partially_evaluate_identities_verifier_loop1_loop0_loop0` | its `mapExceptArray` over `g.polynomials` |
| `plonk/mod.rs:726-733`, `first_simple_selector` | `first_simple_selector` | its `filter`, `map` and `match` (`firstSimple`) |

Patch 03 (kind K2, an iterator chain to a loop) of `formal/extraction/patches` adds
`partially_evaluate_identities_verifier`, which the verifier calls in place of the pinned
`partially_evaluate_identities` (kept for the prover). The two loops and `first_simple_selector` stand for
the pinned chains (`plonk/mod.rs:524-551` at the pin): a `flat_map` over the gates, and
`iter().filter(..).map(..).next()` for the selector. The theorems are about the patched code; that it
computes what the pinned code computes is trusted, and tested on the recorded calls
(`docs/EXTRACTION-PLAN.md` §6).

For each gate in order, and each of its polynomials in order, Rust evaluates the polynomial
(`evaluate_field`), takes the column of the gate's first simple selector, and pushes the pair. The
Reference evaluates all the polynomials of a gate, then attaches the selector to each value. The two
orders give the same list: the selector is pure, and both stop at the first polynomial that fails.

**The Reference's gate step, named.** In the Reference the gate step is a closure inside
`partiallyEvaluateIdentities`, and the theorems need a name to state against. `refGateStep`,
`refOneProof` and `refPartiallyEvaluateIdentities` write the Reference's function with that closure as
a definition of its own, and `partiallyEvaluateIdentities_eq` proves, by `rfl`, that the result is the
Reference's function. Lean checks the copy: a reader need not compare it with the Reference by eye. The
trusted file is unchanged.

**What the theorems assume.** The field (`FieldAs`, decision 131 of `docs/PLAN.md`); the gates related
(`RelGate`: related polynomials, and the same selectors); the evaluation vectors related item by item; a
bound on the number of terms, since Rust's `Vec::push` fails past `usize::MAX` items and the Reference's
`Array` has no bound (as decision 131's bound for the permutation). The slice is decision 135.

**What they give.** `gates_same`: started from terms `out` already pushed (those of the proofs before),
Rust's loop gives `out` followed by the Reference's gate terms, related term by term (the same selector
column, related values), or Rust fails where the Reference has an error.

**Axioms.** Lean's three.

**Not covered.** The rest of the per-proof body (the permutation's, the lookups' and the trash argument's
identities, which have their own slices), the Lagrange prelude (`l_i_range_between`, the domain slice)
and the loop over the proofs.

**Proof strategy.** The selector: Rust's loop is `firstSimple` by induction on the selectors left. The
polynomials of a gate: Rust's loop is the Reference's `mapExceptArray.go`, by induction on the polynomials
left, each evaluated by `evaluate_field_same` with the gates' closures (`verifierCallbacks_shape`). The
gates: Rust's loop is the Reference's left fold, by induction on the gates left. Last, the Reference's
fold from `out` is `out ++` its fold from nothing (`foldlM_refGateStep_append`).
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (Expression Fault Gate VerifyingKey mapExceptArray)

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ## The Reference's gate step, named -/

/-- **The column of the first simple selector** among a gate's queried selectors, if there is one: the
    Reference's `filter`, `map` and `match` (`Verifier.lean`, `partiallyEvaluateIdentities`), as a
    function of the list. -/
def firstSimple (l : List Midfall.Halo2.Selector) : Option Nat :=
  match (l.filter (fun s => s.isSimple)).map (fun s => s.index) with | x :: _ => some x | [] => none

/-- **One gate of the Reference's gate fold**: evaluate the gate's polynomials, then add each value to the
    terms, with the gate's selector column. The closure of `partiallyEvaluateIdentities`
    (`Verifier.lean`, the fold that gives `gateTerms`), with `firstSimple` for its three `let`s. -/
def refGateStep (cb : Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p)))
    (acc : Array (Option Nat × Midfall.Fr p)) (g : Gate (Midfall.Fr p)) :
    Except Fault (Array (Option Nat × Midfall.Fr p)) := do
  let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
  pure (acc ++ (es.map fun e => (firstSimple g.queriedSelectors.toList, e)))

/-- **One proof's terms in the Reference**: the closure `oneProof` of `partiallyEvaluateIdentities`, as a
    definition, with `refGateStep` for its gate step. The rest is the Reference's text. The proof's gate
    terms are `vk.cs.gates.toList.foldlM (refGateStep cb) #[]`, the right side of `gates_same`. -/
def refOneProof {G₁ : Type} (delta : Midfall.Fr p) (vk : VerifyingKey (Midfall.Fr p) G₁)
    (fixedEvals : Array (Midfall.Fr p))
    (permutationsCommon : Midfall.Halo2.Permutation.CommonEvaluated (Midfall.Fr p))
    (x beta gamma theta trashChallenge : Midfall.Fr p) (challenges : Array (Midfall.Fr p))
    (lLast lBlind l0 : Midfall.Fr p)
    (ae ie : Array (Midfall.Fr p))
    (pe : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))
    (le : Array (Midfall.Halo2.Logup.Evals (Midfall.Fr p)))
    (te : Array (Midfall.Halo2.Trash.Eval (Midfall.Fr p))) :
    Except Fault (Array (Option Nat × Midfall.Fr p)) := do
  let cb := Expression.verifierCallbacks (F := Midfall.Fr p) ae fixedEvals ie challenges
  let gateTerms ← vk.cs.gates.toList.foldlM (init := #[]) (refGateStep cb)
  let permEs ← Midfall.Halo2.Permutation.expressions (p := p) vk.cs vk.csDegree pe
    permutationsCommon ae fixedEvals ie l0 lLast lBlind beta gamma x delta
  let chunked ← mapExceptArray
    (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
  let lookupTerms ← (List.zip le.toList chunked.toList).foldlM (init := #[])
    fun acc pair => do
      let es ← Midfall.Halo2.Logup.expressions (p := p) pair.1 l0 lLast lBlind theta beta
        pair.2 ae fixedEvals ie challenges
      pure (acc ++ (es.map fun e => (none, e)))
  let trashTerms ← (List.zip te.toList vk.cs.trashcans.toList).foldlM
    (init := #[]) fun acc pair => do
      let es ← Midfall.Halo2.Trash.expressions (p := p) pair.1 pair.2 trashChallenge
        ae fixedEvals ie challenges
      pure (acc ++ (es.map fun e => (none, e)))
  pure (gateTerms ++ (permEs.map fun e => (none, e)) ++ lookupTerms ++ trashTerms)

/-- **The Reference's `partiallyEvaluateIdentities`, with its closures named**: the Lagrange prelude,
    then each proof's terms (`refOneProof`) appended to those of the proofs before. -/
def refPartiallyEvaluateIdentities {G₁ : Type}
    (delta : Midfall.Fr p) (vk : VerifyingKey (Midfall.Fr p) G₁)
    (fixedEvals : Array (Midfall.Fr p))
    (instanceEvals : Array (Array (Midfall.Fr p)))
    (adviceEvals : Array (Array (Midfall.Fr p)))
    (permutationEvals : Array (Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p))))
    (lookupEvals : Array (Array (Midfall.Halo2.Logup.Evals (Midfall.Fr p))))
    (trashcanEvals : Array (Array (Midfall.Halo2.Trash.Eval (Midfall.Fr p))))
    (permutationsCommon : Midfall.Halo2.Permutation.CommonEvaluated (Midfall.Fr p))
    (x xn beta gamma theta trashChallenge : Midfall.Fr p) (challenges : Array (Midfall.Fr p)) :
    Except Fault (Array (Option Nat × Midfall.Fr p)) := do
  let tri ← Midfall.Halo2.lagrangeTriple vk x xn
  let zipped := List.zip
    (List.zip (List.zip (List.zip adviceEvals.toList instanceEvals.toList)
                permutationEvals.toList) lookupEvals.toList) trashcanEvals.toList
  zipped.foldlM (init := (#[ ] : Array (Option Nat × Midfall.Fr p))) fun acc e => do
    let row ← refOneProof delta vk fixedEvals permutationsCommon x beta gamma theta trashChallenge
      challenges tri.lLast tri.lBlind tri.l0 e.1.1.1.1 e.1.1.1.2 e.1.1.2 e.1.2 e.2
    pure (acc ++ row)

/-- **The named version is the Reference's function.** `refPartiallyEvaluateIdentities` is
    `partiallyEvaluateIdentities`, for all arguments. So a theorem about `refGateStep` is a theorem about
    the Reference's gate fold.

    Proof: `rfl`. The two are the same term once the definitions are unfolded: the closures are inlined
    `let`s in the Reference, and `firstSimple` is its three `let`s. -/
theorem partiallyEvaluateIdentities_eq {G₁ : Type}
    (delta : Midfall.Fr p) (vk : VerifyingKey (Midfall.Fr p) G₁)
    (fixedEvals : Array (Midfall.Fr p))
    (instanceEvals : Array (Array (Midfall.Fr p)))
    (adviceEvals : Array (Array (Midfall.Fr p)))
    (permutationEvals : Array (Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p))))
    (lookupEvals : Array (Array (Midfall.Halo2.Logup.Evals (Midfall.Fr p))))
    (trashcanEvals : Array (Array (Midfall.Halo2.Trash.Eval (Midfall.Fr p))))
    (permutationsCommon : Midfall.Halo2.Permutation.CommonEvaluated (Midfall.Fr p))
    (x xn beta gamma theta trashChallenge : Midfall.Fr p) (challenges : Array (Midfall.Fr p)) :
    Midfall.Halo2.partiallyEvaluateIdentities delta vk fixedEvals instanceEvals adviceEvals
      permutationEvals lookupEvals trashcanEvals permutationsCommon x xn beta gamma theta
      trashChallenge challenges =
    refPartiallyEvaluateIdentities delta vk fixedEvals instanceEvals adviceEvals
      permutationEvals lookupEvals trashcanEvals permutationsCommon x xn beta gamma theta
      trashChallenge challenges := rfl

omit [Fact (Nat.Prime p)] in
/-- **A gate step from `a ++ b` is `a ++` the step from `b`**: the step only appends to its terms.

    Proof: by cases on the evaluation of the polynomials; the values are appended either way
    (`Array.append_assoc`). -/
theorem refGateStep_append (cb : Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p)))
    (a b : Array (Option Nat × Midfall.Fr p)) (g : Gate (Midfall.Fr p)) :
    refGateStep cb (a ++ b) g = (fun r => a ++ r) <$> refGateStep cb b g := by
  unfold refGateStep
  cases mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials with
  | error e => rfl
  | ok es => simp only [except_ok_bind]; exact congrArg Except.ok Array.append_assoc

omit [Fact (Nat.Prime p)] in
/-- **The gate fold from `a ++ b` is `a ++` the fold from `b`.** With `b` empty: the fold from the terms
    of the proofs before is those terms followed by the fold from nothing, the Reference's `gateTerms`.

    Proof: induction on the gates, `refGateStep_append` at each. -/
theorem foldlM_refGateStep_append (cb : Expression.Callbacks (Midfall.Fr p) (Except Fault (Midfall.Fr p)))
    (l : List (Gate (Midfall.Fr p))) :
    ∀ (a b : Array (Option Nat × Midfall.Fr p)),
      l.foldlM (refGateStep cb) (a ++ b) = (fun r => a ++ r) <$> l.foldlM (refGateStep cb) b := by
  induction l with
  | nil => intro a b; rfl
  | cons g l ih =>
    intro a b
    simp only [List.foldlM_cons, refGateStep_append]
    cases refGateStep cb b g with
    | error e => rfl
    | ok r => exact ih a r

/-! ## The relations -/

/-- **A selector of Rust against the Reference's**: the same column index, and both simple or neither.
    Rust's `Selector` is the pair `(usize, bool)` (`circuit.rs:464`). -/
def RelSel (s : Extracted.plonk.circuit.Selector) (s' : Midfall.Halo2.Selector) : Prop :=
  s.1.val = s'.index ∧ s.2 = s'.isSimple

/-- **A term of the batched identity**, Rust's against the Reference's: the same selector column (or none
    in both), and related values. -/
def RelTerm {F : Type} (RF : F → Midfall.Fr p → Prop) (t : Option Usize × F)
    (t' : Option Nat × Midfall.Fr p) : Prop :=
  RelIdx t.1 t'.1 ∧ RF t.2 t'.2

/-- **A gate of Rust against the Reference's**: related polynomials in the same order (`RelExpr`), and the
    same queried selectors in the same order. The name, the constraint names and the queried cells are
    left free: the verifier does not read them. -/
structure RelGate {F : Type} (RF : F → Midfall.Fr p → Prop)
    (g : Extracted.plonk.circuit.Gate F) (g' : Gate (Midfall.Fr p)) : Prop where
  polys : List.Forall₂ (RelExpr RF) g.polys.val g'.polys.toList
  selectors : List.Forall₂ RelSel g.queried_selectors.val g'.queriedSelectors.toList

/-- The number of polynomials of a list of gates: the number of terms the gate loop pushes. -/
def polyCount {F : Type} (gs : List (Extracted.plonk.circuit.Gate F)) : Nat :=
  (gs.map fun g => g.polys.val.length).sum

/-! ## The selector -/

omit [Fact (Nat.Prime p)] in
/-- `firstSimple` of a list that starts with a simple selector: that selector's column. -/
theorem firstSimple_cons_true {x : Midfall.Halo2.Selector} (l : List Midfall.Halo2.Selector)
    (hx : x.isSimple = true) : firstSimple (x :: l) = some x.index := by
  simp [firstSimple, hx]

omit [Fact (Nat.Prime p)] in
/-- `firstSimple` of a list that starts with a selector that is not simple: `firstSimple` of the rest. -/
theorem firstSimple_cons_false {x : Midfall.Halo2.Selector} (l : List Midfall.Halo2.Selector)
    (hx : x.isSimple = false) : firstSimple (x :: l) = firstSimple l := by
  simp [firstSimple, hx]

/-- Rust's `Selector::is_simple` (`circuit.rs:474-476`) of a pair: its second item. -/
theorem selector_is_simple (i : Usize) (b : Bool) :
    Extracted.plonk.circuit.Selector.is_simple (i, b) = .ok b := rfl

/-- Rust's `Selector::index` (`circuit.rs:479-481`) of a pair: its first item. -/
theorem selector_index (i : Usize) (b : Bool) :
    Extracted.plonk.circuit.Selector.index (i, b) = .ok i := rfl

/-- **The loop of `first_simple_selector` is `firstSimple`.** From selector `k`, Rust's loop returns the
    column of the first simple selector from `k` on, or none: what `firstSimple` gives for the
    Reference's selectors from `k`. It never fails.

    Proof: induction on the selectors left. At the end, both give none. Before, by cases on whether
    selector `k` is simple: if it is, both give its column (the same, by `RelSel`); if not, both go on
    with the rest. -/
theorem first_simple_selector_loop_same (s : Slice Extracted.plonk.circuit.Selector)
    (l' : List Midfall.Halo2.Selector) (h : List.Forall₂ RelSel s.val l') :
    ∀ m k, s.val.length - k = m →
      ∃ o, loop (fun it => Extracted.plonk.first_simple_selector_loop.body it) ⟨s, k⟩ = .ok o ∧
        RelIdx o (firstSimple (l'.drop k)) := by
  have hlen := h.length_eq
  intro m
  induction m with
  | zero =>
    intro k hm
    have hk : ¬ k < (s.len : Nat) := by simp; omega
    refine ⟨none, ?_, ?_⟩
    · rw [loop.eq_1]
      simp only [Extracted.plonk.first_simple_selector_loop.body,
        core.slice.iter.IteratorSliceIter.next, dite_eq_right hk, bind_ok, uncurry_apply_pair]
    · rw [List.drop_eq_nil_of_le (by omega)]; exact Option.Rel.none
  | succ m ih =>
    intro k hm
    have hk : k < s.val.length := by omega
    have hk' : k < (s.len : Nat) := by simpa using hk
    have hr : RelSel s.val[k] l'[k] := forall₂_getElem h k hk (by omega)
    rw [loop.eq_1, List.drop_eq_getElem_cons (by omega)]
    simp only [Extracted.plonk.first_simple_selector_loop.body,
      core.slice.iter.IteratorSliceIter.next, dite_eq_left hk', bind_ok, uncurry_apply_pair]
    rcases hsk : s.val[k] with ⟨i, b⟩
    have hr' : RelSel (i, b) l'[k] := hsk ▸ hr
    obtain ⟨hidx, hsimp⟩ := hr'
    cases b with
    | true =>
      rw [firstSimple_cons_true _ hsimp.symm]
      refine ⟨some i, ?_, Option.Rel.some hidx⟩
      simp only [selector_is_simple, selector_index, bind_ok, ↓reduceIte]
    | false =>
      rw [firstSimple_cons_false _ hsimp.symm]
      obtain ⟨o, ho, hR⟩ := ih (k + 1) (by omega)
      refine ⟨o, ?_, hR⟩
      simp only [selector_is_simple, bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ho

/-- **`first_simple_selector` (`plonk/mod.rs:726-733`) is the Reference's `firstSimple`**: for the same
    selectors, it returns the same column, or none in both. It never fails.

    Proof: `first_simple_selector_loop_same` from selector 0. -/
theorem first_simple_selector_same (s : Slice Extracted.plonk.circuit.Selector)
    (l' : List Midfall.Halo2.Selector) (h : List.Forall₂ RelSel s.val l') :
    ∃ o, Extracted.plonk.first_simple_selector s = .ok o ∧ RelIdx o (firstSimple l') := by
  obtain ⟨o, ho, hR⟩ := first_simple_selector_loop_same s l' h _ 0 rfl
  refine ⟨o, ?_, by simpa using hR⟩
  unfold Extracted.plonk.first_simple_selector Extracted.plonk.first_simple_selector_loop
  simp only [core.slice.Slice.iter, bind_ok]
  exact ho

/-- `SameV` against a Reference result mapped by `f`: the relation with `f` applied to the Reference's
    value. -/
theorem SameV.of_map {α β γ : Type} {R : α → γ → Prop} {x : Result α} {y : Except Fault β} (f : β → γ)
    (h : SameV R x (f <$> y)) : SameV (fun a b => R a (f b)) x y := by
  match y, h with
  | .ok _, h => exact h
  | .error _, h => exact h

/-! ## The two loops -/

section Loops

variable {F Repr : Type} (pw : Extracted.ff.WithSmallOrderMulGroup F Repr 3#u8)
  (RF : F → Midfall.Fr p → Prop) {delta : Midfall.Fr p} (hF : FieldAs pw.PrimeFieldInst RF delta)
  {adv' fix' inst' ch' : Array (Midfall.Fr p)} {fix ch : Slice F} {adv inst : alloc.vec.Vec F}
  (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
  (hinst : List.Forall₂ RF inst.val inst'.toList) (hch : List.Forall₂ RF ch.val ch'.toList)

include hF hadv hfix hinst hch

/-- **The loop over a gate's polynomials is the Reference's evaluation of them.** From polynomial `k`,
    with the terms pushed so far, `out`, related to `acc` followed by the values `es0` of the polynomials
    before `k` (each with the gate's selector column): Rust's loop gives terms related to `acc` followed
    by all the values the Reference's `mapExceptArray.go` gives from `k` on, and that is one value for
    each polynomial; or Rust fails where the Reference has an error.

    Hypotheses: those of the section, `RelGate`, and room for the terms left in Rust's vector.

    Proof: induction on the polynomials left. At the end, both stop. Before, both evaluate polynomial `k`
    (`evaluate_field_same` with the gates' closures, `verifierCallbacks_shape`); a failure is the
    failure of both. Rust then takes the selector column (`first_simple_selector_same`), the Reference's
    `firstSimple`, and pushes the pair, and the Reference keeps the value; the induction hypothesis takes
    the rest. -/
theorem gate_polys_loop_same
    (gate : Extracted.plonk.circuit.Gate F) (g' : Gate (Midfall.Fr p)) (hg : RelGate RF gate g')
    (acc : List (Option Nat × Midfall.Fr p)) :
    ∀ (m k : Nat) (out : alloc.vec.Vec (Option Usize × F)) (es0 : Array (Midfall.Fr p)),
      gate.polys.val.length - k = m → k ≤ gate.polys.val.length → es0.size = k →
      List.Forall₂ (RelTerm RF) out.val
        (acc ++ es0.toList.map (fun e => (firstSimple g'.queriedSelectors.toList, e))) →
      out.val.length + m ≤ Usize.max →
      SameV (fun (w : alloc.vec.Vec (Option Usize × F)) (es : Array (Midfall.Fr p)) =>
          List.Forall₂ (RelTerm RF) w.val
            (acc ++ es.toList.map (fun e => (firstSimple g'.queriedSelectors.toList, e))) ∧
          es.size = gate.polys.val.length)
        (loop (fun x => Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0_loop0.body
            pw fix ch adv inst gate x.1 x.2) (⟨alloc.vec.Vec.deref gate.polys, k⟩, out))
        (mapExceptArray.go (fun poly => Expression.evaluate (Expression.verifierCallbacks adv' fix' inst' ch') poly)
          (g'.polys.toList.drop k) es0) := by
  have hlen := hg.polys.length_eq
  simp only [Array.length_toList] at hlen
  have hcb := verifierCallbacks_shape adv' fix' inst' ch'
  intro m
  induction m with
  | zero =>
    intro k out es0 hm hk hes hrel _
    have hk' : ¬ k < ((alloc.vec.Vec.deref gate.polys).len : Nat) := by
      simp [alloc.vec.Vec.deref]; omega
    rw [loop.eq_1, List.drop_eq_nil_of_le (by simp; omega)]
    simp only [Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0_loop0.body,
      core.slice.iter.IteratorSliceIter.next, dite_eq_right hk', bind_ok, uncurry_apply_pair,
      mapExceptArray.go]
    exact ⟨out, rfl, hrel, by omega⟩
  | succ m ih =>
    intro k out es0 hm hk hes hrel hsize
    have hk1 : k < gate.polys.val.length := by omega
    have hk' : k < ((alloc.vec.Vec.deref gate.polys).len : Nat) := by
      simpa [alloc.vec.Vec.deref] using hk1
    have hp : List.Forall₂ (RelExpr RF) (alloc.vec.Vec.deref gate.polys).val g'.polys.toList := by
      simpa [alloc.vec.Vec.deref] using hg.polys
    -- Only the first step's body is unfolded: the rewriting of the selector below must not reach the
    -- body inside the loop, which the induction hypothesis states as it is.
    rw [loop.eq_1, List.drop_eq_getElem_cons (by simp; omega),
      Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0_loop0.body]
    simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left hk', bind_ok, uncurry_apply_pair,
      mapExceptArray.go]
    refine SameV.std_bind_bind (evaluate_field_same pw.PrimeFieldInst RF hF hcb
      (by simpa [alloc.vec.Vec.deref] using hadv) hfix (by simpa [alloc.vec.Vec.deref] using hinst) hch _ _
      (forall₂_getElem hp k (by simpa [alloc.vec.Vec.deref] using hk1) (by simp; omega)))
      fun v v' hv => ?_
    obtain ⟨o, ho, hRo⟩ := first_simple_selector_same (alloc.vec.Vec.deref gate.queried_selectors)
      _ (by simpa [alloc.vec.Vec.deref] using hg.selectors)
    obtain ⟨out1, hout1, hpush⟩ := push_ok out (o, v) (by simp at hsize ⊢; omega)
    simp only [Extracted.plonk.circuit.Gate.impl.queried_selectors, ho, hpush, bind_ok]
    refine ih (k + 1) out1 (es0.push v') (by omega) (by omega) (by simp [hes]) ?_ ?_
    · rw [hout1]
      simpa [List.map_append] using List.rel_append hrel (List.Forall₂.cons ⟨hRo, hv⟩ .nil)
    · rw [hout1]; simp; omega

/-- **The loop over the gates is the Reference's gate fold.** From gate `k`, with the terms pushed so far,
    `out`, related to `acc`: Rust's loop gives terms related to those of the Reference's fold of
    `refGateStep` over the gates from `k`, started from `acc`; or Rust fails where the Reference has an
    error.

    Hypotheses: those of the section, the gates related (`RelGate`), and room in Rust's vector for one
    term per polynomial of the gates left (`polyCount`).

    Proof: induction on the gates left. At the end, both stop. Before, Rust runs the loop over gate
    `k`'s polynomials from `out`, and the Reference evaluates them and appends the terms
    (`gate_polys_loop_same` from polynomial 0); a failure is the failure of both. That loop pushed one
    term per polynomial, so the room left is that of the gates after `k`, and the induction hypothesis
    takes the rest. -/
theorem gates_loop_same
    (gates : Slice (Extracted.plonk.circuit.Gate F)) (gates' : List (Gate (Midfall.Fr p)))
    (hg : List.Forall₂ (RelGate RF) gates.val gates') :
    ∀ (m k : Nat) (out : alloc.vec.Vec (Option Usize × F)) (acc : Array (Option Nat × Midfall.Fr p)),
      gates.val.length - k = m →
      List.Forall₂ (RelTerm RF) out.val acc.toList →
      out.val.length + polyCount (gates.val.drop k) ≤ Usize.max →
      SameV (fun (w : alloc.vec.Vec (Option Usize × F)) (r : Array (Option Nat × Midfall.Fr p)) =>
          List.Forall₂ (RelTerm RF) w.val r.toList)
        (loop (fun x => Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0.body
            pw fix ch adv inst x.1 x.2) (⟨gates, k⟩, out))
        ((gates'.drop k).foldlM (refGateStep (Expression.verifierCallbacks adv' fix' inst' ch')) acc) := by
  have hlen := hg.length_eq
  intro m
  induction m with
  | zero =>
    intro k out acc hm hrel _
    have hk : ¬ k < (gates.len : Nat) := by simp; omega
    rw [loop.eq_1, List.drop_eq_nil_of_le (by omega)]
    simp only [Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0.body,
      core.slice.iter.IteratorSliceIter.next, dite_eq_right hk, bind_ok, uncurry_apply_pair, List.foldlM_nil]
    exact ⟨out, rfl, hrel⟩
  | succ m ih =>
    intro k out acc hm hrel hsize
    have hk : k < gates.val.length := by omega
    have hk' : k < (gates.len : Nat) := by simpa using hk
    have hcount : polyCount (gates.val.drop k) =
        gates.val[k].polys.val.length + polyCount (gates.val.drop (k + 1)) := by
      simp only [polyCount]; rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]
      rfl
    have hgk : RelGate RF gates.val[k] gates'[k] := forall₂_getElem hg k hk (by omega)
    rw [loop.eq_1, List.drop_eq_getElem_cons (by omega),
      Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0.body]
    simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left hk', bind_ok, uncurry_apply_pair,
      List.foldlM_cons, Extracted.plonk.circuit.Gate.polynomials, core.slice.Slice.iter, refGateStep,
      mapExceptArray, Midfall.Halo2.Gate.polynomials, bind_assoc, pure_bind]
    rw [Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0_loop0]
    have hin := gate_polys_loop_same pw RF hF hadv hfix hinst hch gates.val[k] gates'[k] hgk acc.toList
      _ 0 out #[] rfl (Nat.zero_le _) rfl (by simpa using hrel) (by omega)
    rw [List.drop_zero] at hin
    refine SameV.std_bind_bind hin fun w es ⟨hw, hes⟩ => ?_
    simp only [bind_ok]
    refine ih (k + 1) w _ (by omega) (by simpa using hw) ?_
    have h1 := hw.length_eq
    have h2 := hrel.length_eq
    simp at h1 h2
    omega

/-- **The gate terms of Rust are the Reference's** (`plonk/mod.rs:662-668`, the first part of each proof's
    terms). Rust's loop over the gates, started from the terms `out` of the proofs before, gives `out`
    followed by the Reference's gate terms `gates'.toList.foldlM (refGateStep cb) #[]` (the `gateTerms`
    of `refOneProof`, which is the Reference's by `partiallyEvaluateIdentities_eq`), related term by term:
    the same selector column, related values. Or Rust fails where the Reference has an error.

    Hypotheses: the field (`FieldAs`); the gates (`RelGate`); the evaluation vectors related item by item;
    `out` related to `acc`; room in Rust's vector for one term per polynomial (`polyCount`).

    Proof: `gates_loop_same` from gate 0 and `acc`, and the Reference's fold from `acc` is `acc` followed
    by its fold from nothing (`foldlM_refGateStep_append`). -/
theorem gates_same
    (gates : Slice (Extracted.plonk.circuit.Gate F)) (gates' : Array (Gate (Midfall.Fr p)))
    (hg : List.Forall₂ (RelGate RF) gates.val gates'.toList)
    (out : alloc.vec.Vec (Option Usize × F)) (acc : Array (Option Nat × Midfall.Fr p))
    (hrel : List.Forall₂ (RelTerm RF) out.val acc.toList)
    (hsize : out.val.length + polyCount gates.val ≤ Usize.max) :
    SameV (fun (w : alloc.vec.Vec (Option Usize × F)) (r : Array (Option Nat × Midfall.Fr p)) =>
        List.Forall₂ (RelTerm RF) w.val (acc.toList ++ r.toList))
      (Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0 pw ⟨gates, 0⟩ fix ch out adv inst)
      (gates'.toList.foldlM (init := #[]) (refGateStep (Expression.verifierCallbacks adv' fix' inst' ch'))) := by
  have h := gates_loop_same pw RF hF hadv hfix hinst hch gates gates'.toList hg _ 0 out acc rfl hrel
    (by simpa using hsize)
  have e := foldlM_refGateStep_append (Expression.verifierCallbacks adv' fix' inst' ch') gates'.toList acc #[]
  rw [Array.append_empty] at e
  rw [List.drop_zero, e] at h
  have h' := SameV.of_map _ h
  unfold Extracted.plonk.partially_evaluate_identities_verifier_loop1_loop0
  exact SameV.imp (fun w r hw => by simpa using hw) h'

end Loops

end Midfall.Extraction
