import Midfall.Proofs.Algebra.Stages.EarlyCode

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.Calm: code that always goes on

## Purpose
When the evaluation challenge is in the domain, the batch inversion of the Lagrange block sets
`success` to 0, and the block goes on with words that mean nothing until the test of `success`
rejects. This file proves that the block does reach the test, with `success` still 0: the pieces
after the inversion are made of `let`s, assignments to other names, stores and loops of these.
Layer: algebra (SPEC §10), part 1.

## Main definitions
* `calm x c`, `calmL x cs`: the code is made of `let`, assignments, stores, blocks and loops, and it
  never declares or assigns the name `x`.
* `Ext x V V'`: `V'` is `V` with other values, but the same for `x`, behind new variables that are
  not named `x`.

## Main statements
* `calmL_sem`: **calm code ends normally**, from every state, and its variables are an extension
  (`Ext`) of those at the start.
* `calm_next`: **the four pieces after the denominators end normally**, and keep `success`.

## Proof strategy
The induction over the code (`CodeInv`, `Stages/CodeInduct.lean`), whose cases `calm_inv` gives.
`Ext` is reflexive and transitive, and leaving a block gives an extension without new variables.

## Assumptions
None.

## Not covered
What the variables and the store contain afterwards.

## References
`Midfall/Ir/Blocks/Lagrange.lean`; docs/STAGES.md §6 (group W3).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Ir Midfall.Proofs.Algebra

/-! ### Extensions of the variables -/

/-- **`V'` extends `V`**: it is a list with the names of `V`, and with the value that `V` has for
    `x`, behind new variables with other names than `x`. -/
def Ext (x : String) (V V' : Vars) : Prop :=
  ∃ D V₀, V' = D ++ V₀ ∧ V₀.map Prod.fst = V.map Prod.fst ∧ look V₀ x = look V x ∧
    ∀ q ∈ D, q.1 ≠ x

/-- Nothing changed. -/
theorem Ext.refl (x : String) (V : Vars) : Ext x V V :=
  ⟨[], V, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩

/-- A name reads through a list that does not have it. -/
theorem look_through {x : String} : ∀ (D V : Vars), (∀ q ∈ D, q.1 ≠ x) →
    look (D ++ V) x = look V x
  | [], _, _ => rfl
  | q :: D, V, h => by
      rw [List.cons_append, look_cons, ite_eq_right (h q List.mem_cons_self),
        look_through D V fun p hp => h p (List.mem_cons_of_mem _ hp)]

/-- The value of `x` is the one at the start. -/
theorem Ext.look {x : String} {V V' : Vars} (h : Ext x V V') :
    Midfall.Ir.look V' x = Midfall.Ir.look V x := by
  obtain ⟨D, V₀, rfl, -, hx, hD⟩ := h
  rw [look_through D V₀ hD, hx]

/-- Two extensions in a row. -/
theorem Ext.trans {x : String} {V V' V'' : Vars} (h : Ext x V V') (h' : Ext x V' V'') :
    Ext x V V'' := by
  have hl := h'.look.trans h.look
  obtain ⟨D, V₀, rfl, hn, hx, hD⟩ := h
  obtain ⟨D', V₁, rfl, hn', hx', hD'⟩ := h'
  rw [List.map_append, List.map_eq_append_iff] at hn'
  obtain ⟨A, B, rfl, hA, hB⟩ := hn'
  have hA' : ∀ q ∈ A, q.1 ≠ x := fun q hq => by
    have : q.1 ∈ D.map Prod.fst := hA ▸ List.mem_map_of_mem hq
    obtain ⟨p, hp, e⟩ := List.mem_map.mp this
    exact e ▸ hD p hp
  refine ⟨D' ++ A, B, (List.append_assoc _ _ _).symm, hB.trans hn, ?_, fun q hq =>
    (List.mem_append.mp hq).elim (hD' q) (hA' q)⟩
  rw [look_through _ _ hD', look_through _ _ hA'] at hl
  exact hl

/-- A new variable. -/
theorem Ext.let {x y : String} (V : Vars) (w : U256) (h : y ≠ x) : Ext x V ((y, w) :: V) :=
  ⟨[(y, w)], V, rfl, rfl, rfl, fun q hq => by rw [List.mem_singleton.mp hq]; exact h⟩

/-- An assignment to another name. -/
theorem Ext.assign {x y : String} (V : Vars) (w : U256) (h : y ≠ x) : Ext x V (vset V y w) :=
  ⟨[], _, rfl, vset_names V y w, look_vset_ne V y x w h, fun _ h => absurd h List.not_mem_nil⟩

/-- Leaving a block. -/
theorem Ext.restore {x : String} {V V' : Vars} (h : Ext x V V') : Ext x V (restoreV V V') := by
  obtain ⟨D, V₀, rfl, hn, hx, -⟩ := h
  have hl : V₀.length = V.length := by simpa using congrArg List.length hn
  exact ⟨[], V₀, restoreV_own V D V₀ hl, hn, hx, fun _ h => absurd h List.not_mem_nil⟩

/-! ### Calm code -/

mutual
/-- **The statement is calm for `x`**: a `let` or an assignment of another name, a store, or a block
    or loop of calm statements. -/
def calm (x : String) : ACode → Prop
  | .letE y _ | .assign y _ => y ≠ x
  | .store .. => True
  | .block b => calmL x b
  | .forN _ init _ post body => calmL x init ∧ ∀ i, calmL x (post i) ∧ calmL x (body i)
  | _ => False
/-- All statements of the list are calm. -/
def calmL (x : String) : List ACode → Prop
  | [] => True
  | c :: cs => calm x c ∧ calmL x cs
end

/-- The run goes on, in variables that extend `V`. -/
def GoesOn (x : String) (V : Vars) (r : Res) : Prop := ∃ V' σ', r = .next V' σ' ∧ Ext x V V'

/-- Leaving a block. -/
theorem GoesOn.block {x : String} {V : Vars} {r : Res} (h : GoesOn x V r) :
    GoesOn x V (blockRes V r) := by
  obtain ⟨V', σ', rfl, he⟩ := h
  exact ⟨_, σ', rfl, he.restore⟩

/-- **`GoesOn` is carried by the induction over the code** (`CodeInv`), for calm code: every other
    statement is not calm, so its case is empty. -/
theorem calm_inv (C : Ctx) (env : ExecEnv) (ω : Oracle) (x : String) :
    CodeInv C env ω (calm x) (calmL x) (fun V _ r => GoesOn x V r) where
  -- Strategy: the fields one by one; `Ext` is reflexive and transitive, and leaving a block gives
  -- an extension without new variables.
  cons h := h
  block h := h
  ifNZ h := by simp only [calm] at h
  forN h := ⟨h.1, fun j _ => ⟨(h.2 j).2, (h.2 j).1⟩⟩
  arms h := by simp only [calm] at h
  nil V σ := ⟨V, σ, rfl, .refl x V⟩
  seq h₁ h₂ := by
    obtain ⟨_, _, e, h⟩ := h₁
    cases e
    obtain ⟨V'', σ'', e', h'⟩ := h₂
    exact ⟨V'', σ'', e', h.trans h'⟩
  exit _ h _ := h.block
  leaf c hf h V σ := match c, hf, h with
    | .letE y e, _, h => ⟨_, σ, by rw [ACode.sem], .let V _ (by simpa only [calm] using h)⟩
    | .assign y e, _, h => ⟨_, σ, by rw [ACode.sem], .assign V _ (by simpa only [calm] using h)⟩
    | .store _ reg i e, _, _ => ⟨V, _, by rw [ACode.sem], .refl x V⟩
    | .block .., hf, _ | .ifNZ .., hf, _ | .forN .., hf, _ | .call .., hf, _
    | .withCall .., hf, _ | .switch .., hf, _ => False.elim hf
    | .let0 .., _, h | .copyCd .., _, h | .copyM .., _, h | .revert0, _, h | .leave, _, h
    | .callRevert .., _, h | .callFlag .., _, h | .ret .., _, h | .codeCopy .., _, h
    | .pop .., _, h => by simp only [calm] at h
  call h _ := by simp only [calm] at h
  withCall h _ := by simp only [calm] at h

/-- **Calm code ends normally**, from every state, and `x` keeps its value. -/
theorem calmL_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (x : String) :
    (cs : List ACode) → calmL x cs → ∀ V σ, GoesOn x V (semL C env ω cs V σ) :=
  (calm_inv C env ω x).holdsL

/-! ### The Lagrange block -/

/-- **After a failed inversion the block still ends normally**, with `success = 0`, and the test
    after it rejects.

    In words: the four pieces after the denominators neither reject, nor leave, nor return, and do
    not assign `success`, whatever the variables and the store are. They put new variables in front
    of the old ones and change values of old ones; the names stay.

    What it does not say: which values the pieces compute; without the inverses they mean nothing.

    Used by `lagrange_inside` (`Lagrange/Section.lean`), for `x` in the domain. -/
theorem calm_next {C : Ctx} {env : ExecEnv} {ω : Oracle} (P : LagrangePlan) (V : Vars) (σ : Store)
    (h : look V "success" = some 0) :
    ∃ D σ', semL C env ω (toACodeL (lagrangeValuesPC P ++ lBlindPC P ++ instanceEvalPC P ++
        lagrangeResultsPC P)) V σ = .next D σ' ∧ look D "success" = some 0 ∧
      ∃ D₀ V₀, D = D₀ ++ V₀ ∧ V₀.map Prod.fst = V.map Prod.fst ∧ look V₀ "success" = some 0 := by
  obtain ⟨D, σ', h1, h2⟩ := calmL_sem C env ω "success" (toACodeL (lagrangeValuesPC P ++
    lBlindPC P ++ instanceEvalPC P ++ lagrangeResultsPC P)) (by
      simp [lagrangeValuesPC, lBlindPC, instanceEvalPC, lagrangeResultsPC, overTablePC, toACodeL,
        PCode.toACode, calmL, calm]) V σ
  refine ⟨D, σ', h1, h2.look.trans h, ?_⟩
  obtain ⟨D₀, V₀, e, hn, hx, -⟩ := h2
  exact ⟨D₀, V₀, e, hn, hx.trans h⟩

end Midfall.Proofs.Algebra.Stages
