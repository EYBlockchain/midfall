import Midfall.Proofs.Algebra.Stages.Direct.Families
import Midfall.Proofs.Algebra.Stages.Direct.Gates
import Midfall.Proofs.Algebra.Stages.Direct.Head
import Midfall.Proofs.Algebra.Stages.QuotientRel

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Section: the block computes the batched sums

## Purpose
This file puts the parts of the direct quotient's block together, for any program and any functions
of the arguments. Layer: algebra (SPEC §10).

## Main definitions
* `directW`: **the slots that the block may change.**
* `allVals`: the identities of the gates and of the arguments, with their targets.

## Main statements
* `section_sem`: **the block ends normally with the same variables; the result is minus the batched
  main sum, and bucket `s` is the batched sum of its identities.**

## Proof strategy
One theorem for each line or loop, one after the other. After each of them: which slots have
changed, and that the facts that later lines need speak of other slots.

## Assumptions
`Linked`; a statement on each argument's function (`FamilyFn`); the evaluations and `y` are in
memory.

## Not covered
That the identities are those of the verification equation: `Stages/Direct/Block.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`sectionPC`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Assumptions (r)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient (batched)

/-- **The slots that the block may change**: the sums, the powers, the scratch memory of the
    arguments, the region `msm`, and word `e` of the region `data` (the result). -/
def directW (e : Nat) (k : Slot) : Prop := bodyW k ∨ (∃ i, k = .mem "msm" i) ∨ k = .mem "data" e

/-- **All identities**: those of the gates, then those of the arguments, which have the target
    `main`. -/
def allVals (D : Placed r) (ρ : Read → Scal) (fs : List (PFn × List Scal)) :
    List (Target × Scal) := gateVals ρ D.P.gates ++ (fs.flatMap (·.2)).map (Target.main, ·)

/-- A sum is a slot of the block's body. -/
theorem bodyW_acc (t : Target) : bodyW (accSlot t) := by
  cases t <;> simp [bodyW, pieceW, accSlot]

/-- What an argument writes is a slot of the block's body. -/
theorem bodyW_fam {k : Slot} (h : famW k) : bodyW k := by
  rcases h with rfl | ⟨i, rfl⟩ <;> simp [bodyW, pieceW]

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r} {ρ : Read → Scal} {y : Scal}
  {In : Store → Prop}

/-- **The block of the direct quotient.**

    In words: let the evaluations have the values `ρ` and let `y` be the batching challenge, both in
    memory. Let `fs` be the functions of the arguments with the values of their identities, numbered
    after the gates, and let there be `m` identities in all. Then the block ends normally with the
    same variables; the result is minus the batched sum of the identities of the main sum; bucket
    `s` is the batched sum of its identities; only the slots `directW` have changed. -/
theorem section_sem (hL : Linked C.F D) (fs : List (PFn × List Scal)) (hs : Stable famW In)
    (hfs : Numbered (fun f n => FamilyFn C env ω D.P.m y In f.1 n f.2) (fun f => f.2.length)
      D.P.gates.length fs) (hF : ∀ f ∈ fs, C.F.lookup f.1.name = some f.1.sig.2)
    (hm : D.P.gates.length + (fs.map fun f => f.2.length).sum = D.P.m)
    {V : Vars} (hr : look V "r" = some rW) {σ : Store}
    (hρ : ∀ s, σ (.mem "data" (D.dataAt s)) = wd (ρ s))
    (hy : σ (.mem "data" (dataIx D.A.dataBase D.A.y)) = wd y)
    (hi : ∀ σ' : Store, (∀ i, σ' (.mem "data" i) = σ (.mem "data" i)) → In σ') :
    ∃ σ', (sectionPC D (fs.map (·.1))).toACode.sem C env ω V σ = .next V σ' ∧
      σ' (.mem "data" (dataIx D.A.dataBase D.A.quotEval)) =
        wd (-(batched y .main (allVals D ρ fs))) ∧
      (∀ s < D.P.cols.length, σ' (.mem "sel" s) = wd (batched y (.sel s) (allVals D ρ fs))) ∧
      ∀ k, ¬ directW (dataIx D.A.dataBase D.A.quotEval) k → σ' k = σ k := by
  -- Strategy: the lines in order. `σ₁`: the modulus is stored; `σ₂`: the sums are 0; `σ₃`: the
  -- copies; `σ₄`: the powers; `σ₅`: the gates; `σ₆`: the arguments.
  let V₁ : Vars := ("y", wd y) :: V
  let V₂ : Vars := ("q_r", rW) :: V₁
  let σ₁ := σ.set (.mem "msm" 1) rW
  have f₁ : ∀ k, k ≠ .mem "msm" 1 → σ₁ k = σ k := fun k hk => by simp [σ₁, Store.set, hk]
  obtain ⟨σ₂, e₂, h₂, f₂⟩ := zero_sem (C := C) (env := env) (ω := ω) (D := D) (y := y) V₁ σ₁
  have b₂ : Base D ρ σ₂ := ⟨fun s => by
    rw [f₂ _ (by intro t; cases t <;> simp [accSlot]), f₁ _ (by simp), hρ], by
    rw [f₂ _ (by intro t; cases t <;> simp [accSlot])]; simp [σ₁, Store.set]⟩
  obtain ⟨σ₃, e₃, p₃, f₃⟩ := copies_sem (C := C) (env := env) (ω := ω) hL.addr V₁ b₂
  have hq : look V₂ "q_r" = some rW := by simp [V₂, look_cons]
  obtain ⟨σ₄, e₄, h₄, f₄⟩ := powTable_sem (C := C) (env := env) (ω := ω) (D := D) (y := y)
    (V := V₂) hq (by simp [V₂, V₁, look_cons]) σ₃
  have hw : Walk D ρ y [] σ₄ :=
    ⟨⟨p₃.toBase.keep (fun i => f₄ _ (by simp)) (f₄ _ (by simp)),
        fun v hv => (p₃.copied v hv).keep fun i => f₄ _ (by simp)⟩, h₄,
      h₂.keep fun t => by
        rw [f₄ _ (by cases t <;> simp [accSlot]), f₃ _ (by cases t <;> simp [accSlot])],
      by simp, by simp⟩
  obtain ⟨σ₅, e₅, w₅, f₅⟩ := gates_sem (C := C) (env := env) (ω := ω) hL (V := V₂) hq (by omega)
    D.P.gates [] rfl none (by simp) σ₄ hw
  rw [List.length_nil] at e₅
  have d₅ : ∀ i, σ₅ (.mem "data" i) = σ (.mem "data" i) := fun i => by
    rw [f₅ _ (by intro t; cases t <;> simp [accSlot]) (by simp), f₄ _ (by simp), f₃ _ (by simp),
      f₂ _ (by intro t; cases t <;> simp [accSlot]), f₁ _ (by simp)]
  have hl : (gateVals ρ D.P.gates).length = D.P.gates.length := by simp [gateVals]
  obtain ⟨σ₆, e₆, h₆, f₆⟩ := families_sem (C := C) (env := env) (ω := ω) (D := D) (y := y) hs
    (V := V₂) hq fs (gateVals ρ D.P.gates) (by rw [hl]; exact hfs) hF (by rw [hl]; omega) σ₅
    (hi σ₅ d₅) ⟨w₅.modulus, w₅.pow, w₅.sums⟩
  have ht : (allVals D ρ fs).length = D.P.m := by
    simp only [allVals, List.length_append, hl, List.length_map, List.length_flatMap]
    exact hm
  have e₇ := result_sem (C := C) (env := env) (ω := ω) (D := D) (V := V₂) hq
    (h₆.sums.total ht (t := .main) (fun s hs => by cases hs))
  simp only [sectionPC, PCode.toACode]
  refine block_rule ⟨V₂, σ₆.set (.mem "data" (dataIx D.A.dataBase D.A.quotEval))
    (wd (-(batched y .main (allVals D ρ fs)))), ?_, ⟨[("q_r", rW), ("y", wd y)], rfl⟩, ?_,
    fun s hs => ?_, fun k hk => ?_⟩
  · simp only [List.cons_append, List.nil_append, toACodeL, toACodeL_append, PCode.toACode]
    rw [semL_cons_next _ (V' := V₁) (σ' := σ) (by
        simp [ACode.sem, PExpr.toAExpr, AExpr.eval, hy, V₁]),
      semL_cons_next _ (V' := V₁) (σ' := σ₁) (by
        simp [ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, V₁, hr, σ₁]),
      semL_cons_next _ e₂, List.append_assoc, semL_append_next _ e₃, List.cons_append,
      semL_cons_next _ (V' := V₂) (σ' := σ₃) (by
        simp [loadR, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, p₃.modulus, V₂]),
      List.cons_append, semL_cons_next _ e₄, List.nil_append, Qvm.toACodeL_prePC,
      toACodeL_append, toACodeL_append, List.append_assoc, semL_append_next _ e₅,
      semL_append_next _ e₆, toACodeL, toACodeL, semL_single, e₇]
    rfl
  · simp [Store.set, allVals]
  · simp only [Store.set, Slot.mem.injEq]
    rw [ite_eq_right (by simp)]
    exact h₆.sums.total ht (t := .sel s) (fun u hu => by cases hu; exact hs)
  · simp only [directW, not_or] at hk
    have h1 : ∀ t, k ≠ accSlot t := fun t h => hk.1 (h ▸ bodyW_acc t)
    have h2 : ∀ i, k ≠ .mem "msm" i := fun i h => hk.2.1 ⟨i, h⟩
    have h3 : ∀ i, k ≠ .mem "spow" i := fun i h => hk.1 (.inr ⟨i, h⟩)
    simp only [Store.set, hk.2.2, ite_false]
    rw [f₆ k fun h => hk.1 (bodyW_fam h), f₅ k h1 h2, f₄ k h3, f₃ k h2, f₂ k h1, f₁ k (h2 1)]

end

end Midfall.Proofs.Algebra.Stages.Direct
