import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Proofs.Algebra.Stages.EarlyCode

/-!
# Midfall.Proofs.Algebra.Stages.GarbageCode: taking an accepting run apart

## Purpose
The proof of `Garbage` starts from one fact: the run of all sections returned a word. To say
something about one section one must cut the run: every section but the last ends normally, and the
variables between two sections are the variables of the caller with new ones in front. This file has
the first fact, for every code; the second is `next_names` (`CodeInduct.lean`). Layer: algebra
(SPEC §10).

## Main definitions
* `RetFree`, `RetFreeL`: the code has no `return`.
* `Truthy`: `success` is not 0. `QuotOk`: what is needed of the quotient's part of the plan.
* `EntrySplit`: what the code before the sections does on every calldata (the statement of
  `entry_run`).

## Main statements
* `retFreeL_sem`: code without `return` does not return.
* `returned_split`: if `a ++ b` returned and `a` has no `return`, `a` ended normally and `b`
  returned from there.

## Proof strategy
`retFreeL_sem` is an instance of the induction over the code (`CodeInv`, `CodeInduct.lean`):
`retFree_inv` gives its cases. A block, a loop and a call give back the caller's variables by their
number, so only the code's own level counts.

## Assumptions
None. `EntrySplit` is a definition; that it holds is `entry_run` (`Stages/Entry/Run.lean`).

## Not covered
The values of the variables: a run that goes on may have changed any of them.

## References
`Midfall/Ir/Sem.lean`; `Stages/Garbage/`; docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Spec
open Midfall.Ir (ACode Ctx Oracle Precompiles Res Store Vars semL blockRes restoreV vset fnEnv)
open Midfall.Gen (Plan QuotientSection)

/-! ### Code without `return` -/

mutual
/-- The statement has no `return` in it, in any branch or round. -/
def RetFree : ACode → Prop
  | .ret .. => False
  | .block b | .ifNZ _ b | .call _ _ _ _ b | .withCall _ _ _ _ _ _ b => RetFreeL b
  | .forN n init _ post body => RetFreeL init ∧ ∀ j < n, RetFreeL (body j) ∧ RetFreeL (post j)
  | .switch _ n _ arm => ∀ j ≤ n, RetFreeL (arm j)
  | _ => True
/-- No statement of the list has a `return` in it. -/
def RetFreeL : List ACode → Prop
  | [] => True
  | c :: cs => RetFree c ∧ RetFreeL cs
end

/-- The run did not return a word. -/
def NotRet : Res → Prop
  | .returned _ _ => False
  | _ => True

/-- Leaving a block does not return. -/
theorem NotRet.block {V : Vars} {x : Res} (h : NotRet x) : NotRet (blockRes V x) := by
  cases x <;> exact h

/-- **`NotRet` is carried by the induction over the code** (`CodeInv`), for code without
    `return`: no run of such code returns a word. -/
theorem retFree_inv (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    CodeInv C env ω RetFree RetFreeL (fun _ _ r => NotRet r) where
  -- Strategy: the fields one by one; only `return` returns, and a call returns only if its body
  -- does.
  cons h := by simpa only [RetFreeL] using h
  block h := by simpa only [RetFree] using h
  ifNZ h := by simpa only [RetFree] using h
  forN h := by simpa only [RetFree] using h
  arms h := by simpa only [RetFree] using h
  nil _ _ := trivial
  seq _ h := h
  exit _ h _ := h.block
  leaf c hf h V σ := match c, hf, h with
    | .letE .., _, _ | .let0 _, _, _ | .assign .., _, _ | .pop _, _, _ | .leave, _, _
    | .revert0, _, _ | .store .., _, _ | .copyCd .., _, _ | .copyM .., _, _ => trivial
    | .ret .., _, h => h.elim
    | .callRevert s io, _, _ => by
        simp only [ACode.sem]
        split
        · trivial
        · split <;> trivial
    | .callFlag s x io, _, _ => by
        simp only [ACode.sem]
        split <;> trivial
    | .codeCopy _ _ w, _, _ => by
        simp only [ACode.sem]
        split <;> trivial
  call {_ _ _ args _ V σ} h ih := by
    simp only [ACode.sem]
    split
    · trivial
    · rename_i sig _
      have hb := ih h (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
      split
      · trivial
      · trivial
      · trivial
      · rename_i he; rw [he] at hb; exact hb
  withCall {_ _ _ _ _ args _ V σ} h ih := by
    simp only [ACode.sem]
    split
    · trivial
    · rename_i sig _
      have hb := ih h (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
      split
      · trivial
      · trivial
      · trivial
      · rename_i he; rw [he] at hb; exact hb

/-- **A list of statements without `return` does not return.** -/
theorem retFreeL_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (cs : List ACode) → RetFreeL cs → ∀ V σ, NotRet (semL C env ω cs V σ) :=
  (retFree_inv C env ω).holdsL

/-- **A run that returned is cut after code without `return`**: the first part ended normally, and
    the second returned from there. -/
theorem returned_split {C : Ctx} {env : ExecEnv} {ω : Oracle} {a b : List ACode} (ha : RetFreeL a)
    {V : Vars} {σ : Store} {w : U256} {τ : Store}
    (h : semL C env ω (a ++ b) V σ = .returned w τ) :
    ∃ V' σ', semL C env ω a V σ = .next V' σ' ∧ semL C env ω b V' σ' = .returned w τ := by
  rw [Midfall.Proofs.Algebra.semL_append] at h
  have hn := retFreeL_sem C env ω a ha V σ
  cases he : semL C env ω a V σ with
  | next V' σ' => rw [he] at h; exact ⟨V', σ', rfl, h⟩
  | «leave» V' σ' => rw [he] at h; cases h
  | reject => rw [he] at h; cases h
  | returned w' σ' => rw [he] at hn; exact hn.elim

-- Nothing may try to unfold these on the code of a section: the code of a plan is large. A proof
-- about one section unfolds them by name (`unseal RetFree RetFreeL in …`).
attribute [irreducible] RetFree RetFreeL

/-! ### Facts at the cuts -/

/-- **`success` is not 0.** On garbage nothing says that it is 1; the code only tests it for 0. -/
def Truthy (V : Vars) : Prop := (Midfall.Ir.look V "success").getD 0 ≠ 0

/-- **What the garbage half needs of the quotient's part `Q` of the plan.** `QuotientSection` holds
    any code; these two facts say that it is a planner's: no `return`, and in the region `data`,
    where the points are, no write but to `QUOTIENT_EVAL_MPTR`.

    It does not ask that all writes are in `quotW`, the frame of the quotient section: that is false
    of the annotations of the interpreter. Its `switch` has an arm for `fold_selector` at every
    instruction, and where the instruction is another one the arm names bucket 0 (`foldArgs`). In a
    plan without buckets that slot is not in `quotW`. The arm never runs there, but `slotsWL` counts
    every arm. -/
structure QuotOk (p : Plan) (Q : QuotientSection) : Prop where
  /-- The block has no `return`. -/
  retFree : RetFreeL (Midfall.Ir.toACodeL [Q.code])
  /-- The only word of `data` that the block names as written is `QUOTIENT_EVAL_MPTR`. -/
  writes : ∀ i, slotsWL (Midfall.Ir.toACodeL [Q.code]) (.mem .data i) → i = slotIx p .quotientEval

/-! ### The code before the sections -/

/-- **What the code before the sections does on every calldata**: the statement of `entry_run`
    (`Stages/Entry/Run.lean`). On a calldata of the right shape, with the pointer in its place, the
    run is the run of the sections; on any other calldata it is rejected. -/
def EntrySplit (H : Halo2.Hash) (I : GenInput) (p : Plan) (Q : QuotientSection) (A : Artifacts)
    (W : ExecEnv) (Pc : Precompiles) : Prop :=
  ∀ (fmp v : U256) (cd : Bytes), cd.size < 2 ^ 256 →
    (ShapeOk cd.data.toList p → (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) →
      runOn A fmp W Pc H v cd = semL A.ctx (callEnv W H v cd) (.ordinary Pc) (restC p Q)
        (entryV W) (entryS A fmp p)) ∧
    (¬ (ShapeOk cd.data.toList p ∧ (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase)) →
      runOn A fmp W Pc H v cd = .reject)

end Midfall.Proofs.Algebra.Stages
