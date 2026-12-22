import Midfall.Proofs.Algebra.Stages.QuotientSum
import Midfall.Proofs.Code

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Helpers: the steps of an expression, for both ways to fold

## Purpose
The bodies of the lookups and of the trash arguments compute expressions by steps. A fifth power is
a call of the helper `q_pow5`, and this helper has two definitions: in the interpreter's contract
the modulus is a constant, in the direct quotient it is loaded from a word. This file proves that
the steps compute the same in both cases, if the word is there, and names the helpers that some code
needs. Layer: algebra (SPEC §10).

## Main definitions
* `HelpersIn`: **the helpers that some code calls are in the table of functions**, with the given
  definition of `q_pow5`.

## Main statements
* `HelpersIn.mono` and the lemmas after it: from the whole code to a part.
* `pow5PF_sem`: **a call of `q_pow5` gives the fifth power**, for both definitions.
* `semL_stepsF`: **running the steps computes their denotation**, for both definitions.

## Proof strategy
`semL_steps` (`Midfall/Ir/Blocks/Quotient/Steps.lean`) is the theorem for the constant modulus. For
the other definition the meaning of every step is that of the step with the constant modulus, under
a table of functions that has the other `q_pow5` in front (`withPow5`); so `semL_steps` for this
table gives the result.

## Assumptions
None.

## Not covered
That the printed address of the word is right: the coverage layer.

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean` (`qPow5PF`, `qPow5DirectPF`); PLAN §3, decision 107;
ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen.Quotient (callsL callsP)
open Midfall.Proofs Midfall.Proofs.Algebra

/-! ### The helpers that code needs -/

/-- **The helpers that the lines `c` call are in the table of functions**, as printed; `q5` is the
    definition of `q_pow5`. -/
def HelpersIn (C : Ctx) (q5 : PFn) (c : List PCode) : Prop :=
  ∀ f ∈ [q5, qLimb7PF false, qLimb7PF true], f.name ∈ callsL c →
    C.F.lookup f.name = some (PFn.sig f).2

section HelpersIn
variable {C : Ctx} {q5 : PFn}

/-- Code that calls no more needs no more helpers. -/
theorem HelpersIn.mono {c c' : List PCode} (h : HelpersIn C q5 c)
    (hs : ∀ x ∈ callsL c', x ∈ callsL c) : HelpersIn C q5 c' :=
  fun f hf hc => h f hf (hs _ hc)

/-- The helpers of the first part of the code. -/
theorem HelpersIn.left {a b : List PCode} (h : HelpersIn C q5 (a ++ b)) : HelpersIn C q5 a :=
  h.mono fun _ hx => by rw [callsL_append]; exact List.mem_append_left _ hx

/-- The helpers of the second part. -/
theorem HelpersIn.right {a b : List PCode} (h : HelpersIn C q5 (a ++ b)) : HelpersIn C q5 b :=
  h.mono fun _ hx => by rw [callsL_append]; exact List.mem_append_right _ hx

/-- The helpers of one statement of the code. -/
theorem HelpersIn.single {c : PCode} {cs : List PCode} (h : HelpersIn C q5 cs) (hc : c ∈ cs) :
    HelpersIn C q5 [c] :=
  h.mono fun _ hx => callsL_mem hc (by simpa [callsL] using hx)

/-- The helpers of the lines in braces. -/
theorem HelpersIn.block {l : List PCode} (h : HelpersIn C q5 [.block l]) : HelpersIn C q5 l :=
  h.mono fun _ hx => by simpa [callsL, callsP] using hx

end HelpersIn

/-! ### The fifth power -/

section Lines
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **A call of `q_pow5` gives the fifth power**, for both definitions: with the helper in the
    table, `let x := q_pow5(a)` binds `x` to `a · (a² · a²)`. `hσ`: for the direct quotient, the
    word from which the helper loads the modulus has the modulus. Used by `step_transfer`. -/
theorem pow5PF_sem (F : Folding) (m : MainMap) (x : String) (a : AExpr) (V : Vars) {σ : Store}
    (hσ : HelpOk F σ) (hF : C.F.lookup (F.pow5PF m).name = some (PFn.sig (F.pow5PF m)).2) :
    (ACode.call true [x] (F.pow5PF m).name [a] (toACodeL (F.pow5PF m).body)).sem C env ω V σ =
      .next ((x, let v := a.eval env V σ; mulR v (mulR (mulR v v) (mulR v v))) :: V) σ := by
  cases F with
  | horner => exact qPow5_sem C env ω x a V σ hF
  | weighted n =>
    replace hσ : σ (.mem "msm" 1) = rW := hσ
    rw [call_sem C env ω ((Folding.weighted n).pow5PF m) rfl x [a] V _ σ hF rfl]
    simp [Folding.pow5PF, qPow5DirectPF, PFn.sig, fnEnv, valOf, restoreV, vset, PExpr.toAExpr,
      AExpr.eval, look_cons, pmulmod, pv, mulR, hσ]

/-- The table of functions with the `q_pow5` of the interpreter's contract in front. Used in the
    proof of `semL_stepsF` only. -/
def withPow5 (C : Ctx) : Ctx := { C with F := PFn.sig qPow5PF :: C.F }

/-- **A step means the same with both definitions of `q_pow5`**, each under its table of functions.
    Used by `semL_stepsF`. -/
theorem step_transfer (F : Folding) (m : MainMap) (D : Nat) (s : QStep) (V : Vars) {σ : Store}
    (hσ : HelpOk F σ) (hh : HelpersIn C (F.pow5PF m) [s.toPCode D (F.pow5PF m)]) :
    (s.toPCode D (F.pow5PF m)).toACode.sem C env ω V σ =
      (s.toPCode D).toACode.sem (withPow5 C) env ω V σ := by
  cases s with
  | pow5 x a =>
    have h1 := hh (F.pow5PF m) (by simp) (by simp [QStep.toPCode, callsL, callsP])
    exact (pow5PF_sem C env ω F m x (.var a) V hσ h1).trans
      (qPow5_sem (withPow5 C) env ω x (.var a) V σ (by simp [withPow5, PFn.sig])).symm
  | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
    have h1 := hh (qLimb7PF w) (by cases w <;> simp) (by simp [QStep.toPCode, callsL, callsP])
    have h2 : (withPow5 C).F.lookup (qLimb7PF w).name = C.F.lookup (qLimb7PF w).name := by
      cases w <;> simp [withPow5, PFn.sig, qPow5PF, qLimb7PF, List.lookup]
    simp only [QStep.toPCode, PCode.toACode, List.map_cons, List.map_nil]
    rw [qLimb7_sem C env ω w x _ _ _ _ _ _ _ V σ h1,
      qLimb7_sem (withPow5 C) env ω w x _ _ _ _ _ _ _ V σ (h2.trans h1)]
  | _ => rfl

/-- **Running the steps computes the denotation**, for both definitions of `q_pow5`.

    In words: from variables in which `r` is the modulus, and a store with what `q_pow5` reads
    (`HelpOk`), a list of steps ends normally with one more name for every step, the last step's
    innermost, and every name `x` then has the value `stepsDen … x`; the store does not change.
    `hd`: no step binds `r`. `hh`: the helpers that the steps call are declared.

    Used by `lines_sem`. -/
theorem semL_stepsF (F : Folding) (m : MainMap) (D : Nat) (ss : List QStep) (V : Vars) {σ : Store}
    (hr : look V "r" = some rW) (hσ : HelpOk F σ) (hd : ∀ s ∈ ss, s.dst ≠ "r")
    (hh : HelpersIn C (F.pow5PF m) (ss.map (QStep.toPCode D (F.pow5PF m)))) :
    ∃ W, semL C env ω (toACodeL (ss.map (QStep.toPCode D (F.pow5PF m)))) V σ = .next (W ++ V) σ ∧
      W.map Prod.fst = (ss.map QStep.dst).reverse ∧
      ∀ x, valOf (W ++ V) x = stepsDen (dataMem D σ) ss (valOf V) x := by
  -- Strategy: `step_transfer` along the list. A step leaves the store as it is, so `q_pow5` finds
  -- its word at every step. Then `semL_steps` under the other table.
  have hF : ∀ s ∈ ss, ∀ f, s.helper = some f →
      (withPow5 C).F.lookup f.name = some (PFn.sig f).2 := by
    intro s hs f hf
    cases s with
    | pow5 x a => cases hf; simp [withPow5, PFn.sig]
    | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
      cases hf
      have h1 := (hh.single (List.mem_map_of_mem hs)) (qLimb7PF w) (by cases w <;> simp)
        (by simp [QStep.toPCode, callsL, callsP])
      rw [← h1]
      cases w <;> simp [withPow5, PFn.sig, qPow5PF, qLimb7PF, List.lookup]
    | _ => cases hf
  have key : ∀ (l : List QStep) (V : Vars), (∀ s ∈ l, s ∈ ss) → look V "r" = some rW →
      semL C env ω (toACodeL (l.map (QStep.toPCode D (F.pow5PF m)))) V σ =
        semL (withPow5 C) env ω (toACodeL (l.map (QStep.toPCode D))) V σ := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons s l ih =>
      intro V hl hr
      have hs := hl s (by simp)
      have h1 := step_transfer C env ω F m D s V hσ (hh.single (List.mem_map_of_mem hs))
      have h2 := sem_step (withPow5 C) env ω D s V σ hr (hF s hs)
      simp only [List.map_cons, toACodeL]
      rw [semL_cons_next _ (h1.trans h2), semL_cons_next _ h2]
      exact ih _ (fun t ht => hl t (by simp [ht])) (by simpa [look_cons, hd s hs] using hr)
  rw [key ss V (fun _ h => h) hr]
  exact semL_steps (withPow5 C) env ω D ss V σ hr fun s hs => ⟨hd s hs, hF s hs⟩

end Lines

end Midfall.Proofs.Algebra.Stages
