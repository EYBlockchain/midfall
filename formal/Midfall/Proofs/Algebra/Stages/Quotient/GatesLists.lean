import Midfall.Proofs.Algebra.Stages.QuotientEval
import Midfall.Proofs.Algebra.Stages.QuotientGates

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.GatesLists: the printed gates and the typed gates

## Purpose
The generator prints the gates that are not in the interpreter's program as Yul: `identsOf` selects
the gates of one form (inline or native) from four lists of the planner and makes the lines of each.
The typed stage has one list of identities, `gateItems`. This file proves that the two lists
correspond, entry by entry, and that the helpers that a gate's lines call are helpers of the block.
`inline_adds` and `native_adds` (`Gates.lean`) use it. Layer: algebra (SPEC §10).

## Main definitions
* `IdentFor`: a printed identity is made for an identity of the typed stage.

## Main statements
* `callsL_flatMap`, `helpersOf_mono`: the functions that a part of
  some lines calls are among those of the whole.
* `helper_ident`: the helper of a step is a helper of its identity's lines.
* `inlineItems_eq`: the inline identities are the first ones.
* `gateItems_length`: there is one typed identity for each form.
* `identsOf_items`: **the printed identities of one form are made for the typed ones of this form.**

## Proof strategy
All lists come from one walk over the polynomials of the gates. `gate_rows` puts the entries with
the same number side by side, by induction on this walk; the selection of a form keeps the
correspondence (`List.rel_filter`), and so does the last step, which makes the lines
(`forall₂_join`).

## Assumptions
None.

## Not covered
What the printed lines compute: `Stages/Quotient/Gates.lean`.

## References
`Midfall/Gen/Plan/Quotient/Parts.lean` (`gateExprs`, `identsOf`, `helpersOf`),
`Midfall/Proofs/Quotient/Program.lean` (`loopItems_eq`, the same for the other gates); SPEC §7.4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### The helpers that lines call -/

/-- A part of a list calls what the list calls. -/
theorem callsL_flatMap {α : Type} {f : α → List PCode} {a : α} {l : List α} (h : a ∈ l) :
    ∀ x ∈ callsL (f a), x ∈ callsL (l.flatMap f) := by
  intro x hx
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.flatMap_cons, callsL_append, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hx
    · exact .inr (ih h)

/-- **Lines that call no other function need no other helper.** -/
theorem helpersOf_mono {c d : List PCode} (h : ∀ x ∈ callsL c, x ∈ callsL d) :
    ∀ f ∈ helpersOf c, f ∈ helpersOf d := by
  intro f hf
  simp only [helpersOf, List.mem_filter, List.contains_iff_mem] at hf ⊢
  exact ⟨hf.1, h _ hf.2⟩

/-- **The helper of a step is one of the helpers of its identity's lines.** -/
theorem helper_ident (M : MainMap) {i : QIdent} {s : QStep} (hs : s ∈ i.steps) {f : PFn}
    (hf : s.helper = some f) : f ∈ helpersOf (identPC M i) := by
  have hc : f ∈ [qPow5PF, qLimb7PF false, qLimb7PF true] ∧
      f.name ∈ callsP (s.toPCode M.dataBase) := by
    cases s <;> simp only [QStep.helper, reduceCtorEq, Option.some.injEq] at hf
    · subst hf; simp [QStep.toPCode, callsP]
    · next w _ _ _ _ _ _ _ _ => subst hf; cases w <;> simp [QStep.toPCode, callsP]
  refine List.mem_filter.2 ⟨hc.1, ?_⟩
  rw [List.contains_iff_mem, identPC, callsL, List.mem_append]
  refine .inl ?_
  rw [identEvalPC, callsP]
  exact callsL_mem (List.mem_append_left _ (List.mem_map_of_mem hs)) hc.2

/-! ### Lists -/

/-- Two lists that both correspond to a third one correspond to each other. -/
theorem forall₂_join {α β γ : Type} {A : α → β → Prop} {B : α → γ → Prop} {l : List α} {m : List β}
    {n : List γ} (h : List.Forall₂ A l m) (h' : List.Forall₂ B l n) :
    List.Forall₂ (fun x y => ∃ z ∈ l, A z x ∧ B z y) m n := by
  induction h generalizing n with
  | nil => cases h'; exact .nil
  | cons h1 _ ih =>
    cases h' with
    | cons h2 h3 =>
      exact .cons ⟨_, by simp, h1, h2⟩ ((ih h3).imp fun _ _ ⟨z, hz, h⟩ => ⟨z, by simp [hz], h⟩)

/-- The inline identities are the first ones. -/
theorem inlineItems_eq {p : ℕ} {forms : List Form} (h : inlineFirst forms = true) :
    ∀ {l : List (Item p)}, l.length = forms.length →
      ((forms.zip l).filter fun x => decide (x.1 = .inline)).map (·.2) =
        l.take (forms.count .inline) := by
  induction forms with
  | nil => intro l hl; rw [List.eq_nil_of_length_eq_zero hl]; rfl
  | cons f fs ih =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons i l =>
      have hl' : l.length = fs.length := by simpa using hl
      by_cases hf : f = .inline
      · subst hf
        simpa using ih (by simpa [inlineFirst] using h) hl'
      · have ha : ∀ g ∈ f :: fs, g ≠ .inline := by
          simpa [inlineFirst, List.dropWhile_cons, hf] using h
        rw [List.count_eq_zero.2 fun hm => ha _ hm rfl, List.take_zero, List.map_eq_nil_iff,
          List.filter_eq_nil_iff]
        exact fun x hx => by simpa using ha _ (List.of_mem_zip hx).1

/-! ### The rows of the gates' identities -/

section Rows
variable {cs : ConstraintSystem (Fr r)} {L : QLayout}

/-- **The rows of the two sides**, one for each polynomial of the gates.

    In words: let the polynomials `es` be lowered to `ns`. Then the generator's row (form, lowered
    polynomial, gate, gap) and the typed row (form, identity) with the same number have the same
    form, and the identity has the gate's target, the gap and the value of the polynomial. The lists
    may have any lengths; both sides stop at the shortest one. -/
theorem gate_rows (a : IdIn (Fr r)) {es : List (Expression (Fr r))} {ns : List NExpr}
    (h : List.Forall₂ (fun e n => lowerN cs L e = .ok n) es ns) :
    ∀ (fs : List Form) (gs : List (GateId r)) (us : List (Option ℕ)),
      List.Forall₂ (fun (x : (Form × NExpr) × (GateId r × Option ℕ)) (z : Form × Item r) =>
          z.1 = x.1.1 ∧ ∃ e, lowerN cs L e = .ok x.1.2 ∧ z.2 = ⟨x.2.1.target, x.2.2, exprT a e⟩)
        ((fs.zip ns).zip (gs.zip us))
        (fs.zip (mkItems (gs.map (·.target)) us (es.map (exprT a)))) := by
  induction h with
  | nil => intro fs gs us; simp [mkItems]
  | @cons e n es ns h _ ih =>
    intro fs gs us
    cases fs with
    | nil => simp
    | cons f fs =>
      cases gs with
      | nil => simp [mkItems]
      | cons g gs =>
        cases us with
        | nil => simp [mkItems]
        | cons u us => exact .cons ⟨rfl, e, h, rfl⟩ (ih fs gs us)

end Rows

section Planned
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}

/-- There is one typed identity for each form. -/
theorem gateItems_length (S : QPlanned p vk Q D) (a : IdIn (Fr r)) :
    (gateItems a vk.cs D.program).length = D.forms.length := by
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  exact items_length K (by simpa using congrArg List.length (gate_targets (a := a) K.gate))

/-- **The printed identity `i` is made for the identity `z`** of the typed stage: its lines are
    those of a polynomial `e` with the value of `z`, and its target and gap are those of `z`; the
    bucket exists, and the gap is 0 or in the table of powers. These are the hypotheses of
    `ident_adds`, except the one on the helpers. -/
def IdentFor (p : Plan) (vk : VerifyingKey (Fr r) G) (Q : QuotientBlock) (a : IdIn (Fr r))
    (i : QIdent) (z : Item r) : Prop :=
  ∃ e n, lowerN vk.cs p.qWords.toQLayout e = .ok n ∧
    boundIdent (gateIdent n z.target z.gap) = .ok i ∧ z.val = exprT a e ∧
    (∀ s, z.target = .sel s → s < Q.cfg.nsel) ∧ (z.gap.getD 0 = 0 ∨ z.gap.getD 0 < Q.cfg.npow)

/-- **The printed identities of one form are made for the typed identities of this form.**

    In words: when the generator makes the lines `is` of the gates with the form `f`, then there
    are as many as typed identities with this form, and entry number `k` is made for identity number
    `k`: the lines are those of a polynomial whose value is the identity's, with the identity's
    target and gap; the bucket of the target exists, and the gap is in the table of powers.

    Used by `inline_adds` and `native_adds`. -/
theorem identsOf_items (S : QPlanned p vk Q D) (a : IdIn (Fr r)) {f : Form} {is : List QIdent}
    (h : identsOf D.program (D.forms.zip D.exprs) f = .ok is) :
    List.Forall₂ (IdentFor p vk Q a) is
      (((D.forms.zip (gateItems a vk.cs D.program)).filter fun x => decide (x.1 = f)).map
        (·.2)) := by
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  have F := quotFacts S
  -- the polynomials, lowered for generated code
  have he : List.Forall₂ (fun e n => lowerN vk.cs p.qWords.toQLayout e = .ok n)
      (vk.cs.gates.toList.flatMap (·.polys.toList)) D.exprs := by
    have h1 := S.parts.exprs
    rw [S.cs] at h1
    refine (mapM_ok h1).imp fun e n h => ?_
    unfold liftQ Except.mapError at h
    split at h <;> cases h
    assumption
  have hv : (gateIdsT a vk.cs).map (·.2) =
      (vk.cs.gates.toList.flatMap (·.polys.toList)).map (exprT a) := by
    simp [gateIdsT, List.map_flatMap, Gate.polynomials, Function.comp_def]
  have h2 := gate_rows a he D.forms D.program.gates D.program.gaps
  rw [← hv] at h2
  have h3 := List.rel_filter (p := fun x => decide (x.1.1 = f)) (q := fun x => decide (x.1 = f))
    (fun x z h => by simp [h.1]) h2
  rw [List.forall₂_map_right_iff]
  refine (forall₂_join (mapM_ok h) h3).imp fun i z ⟨x, hx, h4, h5, e, h6, h7⟩ => ?_
  obtain ⟨g1, g2⟩ := List.of_mem_zip (List.of_mem_zip (List.mem_filter.1 hx).1).2
  rw [h7]
  exact ⟨e, _, h6, h4, rfl, fun s hs => by
    rw [F.nsel, F.cols]; exact gateIds_sel K.gate _ g1 s hs, F.gaps _ g2⟩

end Planned

end Midfall.Proofs.Algebra.Stages
