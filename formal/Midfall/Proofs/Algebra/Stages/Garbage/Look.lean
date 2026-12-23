import Midfall.Proofs.Algebra.Local
import Midfall.Proofs.Algebra.Stages.GarbageCode
import Midfall.Proofs.Lowering.Call

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Look: a variable that code does not name keeps its value

## Purpose
The proofs about garbage read a run of which nothing is known. They need, of most of the code, only
that `r` is still the modulus and that `success` was not set back. This file says so for any code
that does not name the variable as assigned. Layer: algebra (SPEC §10).

## Main definitions
* `SameLook x V`: a result that goes on has the value of `x` that `V` has.

## Main statements
* `sameLookL`: a run of code that does not name `x` as assigned and goes on keeps `x`.
* `look_next`: **if `x` is not in `assignsL cs`, a run of `cs` that goes on keeps `x`**.
* `look_block`: the same for a block of which only the inner run is known.
* `ne_idx`: an indexed name differs from every name with another stem.

## Proof strategy
The induction over the code (`CodeInv`, `CodeInduct.lean`), whose cases `sameLook_inv` gives. A
block drops the variables that it declared; by `next_names` they are among the names of the code,
so `x` is not one of them, and its value is that of the outer variable.

## Assumptions
None.

## Not covered
Code that ends with `leave`: no section has one at its own level.

## References
`Midfall/Ir/Code.lean` (`assignsL`); `Stages/CodeInduct.lean` (`next_names`, `CodeInv`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Ir (ACode Ctx Oracle Store Vars Res semL look vset vsetMany blockRes restoreV fnEnv
  assignsL idxName)

/-- A result that goes on has the value of `x` that `V` has. -/
def SameLook (x : String) (V : Vars) : Res → Prop
  | .next V' _ => look V' x = look V x
  | _ => True

/-- What a piece of code declares at its own level, it names as assigned. -/
theorem declsL_sub : ∀ (cs : List ACode) {x : String}, x ∈ declsL cs → x ∈ assignsL cs
  | [], _, h => by cases h
  | c :: cs, x, h => by
      simp only [declsL, List.flatMap_cons, List.mem_append] at h
      simp only [assignsL, List.mem_append]
      rcases h with h | h
      · refine .inl ?_
        cases c with
        | letE y e => exact h
        | let0 y => exact h
        | call d rets f args inst =>
            cases d with
            | true => exact h
            | false => cases h
        | withCall d y hv e f args inst =>
            cases d with
            | true => exact h
            | false => cases h
        | _ => cases h
      · exact .inr (declsL_sub cs h)

/-- **A block**: a name that the block does not declare has after it the value that it had at the
    end of the inner run. -/
theorem look_block {N : List String} {x : String} {V V' : Vars} (h : ExtendsBy N V V')
    (hx : x ∉ N) : look (restoreV V V') x = look V' x := by
  obtain ⟨D, W, rfl, hW, hD⟩ := h
  rw [restoreV_names hW, Midfall.Ir.look_append_of_not_mem fun hm => hx (hD x hm)]

/-- The value after a block whose inner run keeps `x`. -/
theorem SameLook.block {x : String} {N : List String} {V : Vars} {y : Res}
    (h : SameLook x V y) (hn : ExtRes N V y) (hx : x ∉ N) : SameLook x V (blockRes V y) := by
  cases y with
  | next V' σ => exact (look_block hn hx).trans h
  | «leave» V' σ => trivial
  | reject => trivial
  | returned w σ => trivial

/-- **`SameLook` is carried by the induction over the code** (`CodeInv`), for code that does not
    name `x` as assigned. Where a block ends, the variables that it drops are among those that it
    declares, so `x` is not one of them (`declsL_sub`). -/
theorem sameLook_inv (C : Ctx) (env : ExecEnv) (ω : Oracle) (x : String) :
    CodeInv C env ω (fun c => x ∉ c.assigns) (fun cs => x ∉ assignsL cs)
      (fun V _ r => SameLook x V r) where
  -- Strategy: the fields one by one. A `let` puts another name in front; an assignment and a call
  -- set other names.
  cons h := by simpa only [assignsL, List.mem_append, not_or] using h
  block h := by simpa only [ACode.assigns] using h
  ifNZ h := by simpa only [ACode.assigns] using h
  forN h := by
    simp only [ACode.assigns, List.mem_append, List.mem_flatMap, List.mem_range, not_or,
      not_exists, not_and] at h
    exact ⟨h.1, fun j hj => h.2 j hj⟩
  arms h := by
    simp only [ACode.assigns, List.mem_flatMap, List.mem_range, not_exists, not_and] at h
    exact fun j hj => h j (Nat.lt_succ_of_le hj)
  nil _ _ := rfl
  seq {_ _ _ _ r} h₁ h₂ := by
    cases r with
    | next V'' σ'' => exact Eq.trans h₂ h₁
    | «leave» V'' σ'' => trivial
    | reject => trivial
    | returned w σ'' => trivial
  exit {L _ _ _} hL h hn := h.block hn fun hx => hL (declsL_sub L hx)
  leaf c hf h V σ := match c, hf, h with
    | .letE y _, _, h | .let0 y, _, h => by
        simp only [ACode.assigns, List.mem_singleton] at h
        simp only [ACode.sem, SameLook]
        rw [Midfall.Ir.look_cons, ite_eq_right (Ne.symm h)]
    | .assign y e, _, h => by
        simp only [ACode.assigns, List.mem_singleton] at h
        exact Midfall.Ir.look_vset_ne V y x _ (Ne.symm h)
    | .pop _, _, _ | .store .., _, _ | .copyCd .., _, _ | .copyM .., _, _ => rfl
    | .leave, _, _ | .revert0, _, _ | .ret .., _, _ => trivial
    | .callRevert s io, _, _ => by
        simp only [ACode.sem]
        split
        · trivial
        · split
          · rfl
          · trivial
    | .callFlag s y io, _, h => by
        simp only [ACode.assigns, List.mem_singleton] at h
        simp only [ACode.sem]
        split <;> exact Midfall.Ir.look_vset_ne V y x _ (Ne.symm h)
    | .codeCopy _ _ w, _, _ => by
        simp only [ACode.sem]
        split <;> rfl
  call {decl rets _ _ _ V _} h _ := by
    simp only [ACode.assigns] at h
    simp only [ACode.sem]
    split
    · trivial
    · have key : ∀ rvs : List U256,
          look (if decl then rets.zip rvs ++ V else vsetMany V rets rvs) x = look V x := by
        intro rvs
        cases decl with
        | true =>
            refine Midfall.Ir.look_append_of_not_mem fun hm => h ?_
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
            exact (List.of_mem_zip hab).1
        | false => exact Midfall.Proofs.Lowering.look_vsetMany_not_mem V rets rvs x h
      split
      · exact key _
      · exact key _
      · trivial
      · trivial
  withCall {decl y _ _ _ _ _ V _} h _ := by
    simp only [ACode.assigns, List.mem_singleton] at h
    simp only [ACode.sem]
    split
    · trivial
    · have key : ∀ v : U256, look (if decl then (y, v) :: V else vset V y v) x = look V x := by
        intro v
        cases decl with
        | true =>
            simp only [ite_true]
            rw [Midfall.Ir.look_cons, ite_eq_right (Ne.symm h)]
        | false => exact Midfall.Ir.look_vset_ne V y x v (Ne.symm h)
      split
      · exact key _
      · exact key _
      · trivial
      · trivial

/-- **Code keeps every variable that it does not name as assigned**, on every run that goes on. -/
theorem sameLookL (C : Ctx) (env : ExecEnv) (ω : Oracle) (x : String) :
    (cs : List ACode) → x ∉ assignsL cs → ∀ V σ, SameLook x V (semL C env ω cs V σ) :=
  (sameLook_inv C env ω x).holdsL

/-- **The form for use**: `x` has its old value after code that does not name it as assigned. -/
theorem look_next {C : Ctx} {env : ExecEnv} {ω : Oracle} {x : String} {cs : List ACode}
    (h : x ∉ assignsL cs) {V V' : Vars} {σ σ' : Store}
    (hr : semL C env ω cs V σ = .next V' σ') : look V' x = look V x := by
  have := sameLookL C env ω x cs h V σ
  rw [hr] at this
  exact this

/-- The names that two lists assign. -/
theorem assignsL_append (a b : List ACode) : assignsL (a ++ b) = assignsL a ++ assignsL b := by
  induction a with
  | nil => simp [assignsL]
  | cons c a ih => simp [assignsL, ih]

/-- The names that a list of statements, one for each element, assigns. -/
theorem assignsL_map {α : Type} (f : α → ACode) (l : List α) :
    assignsL (l.map f) = l.flatMap fun a => (f a).assigns := by
  induction l with
  | nil => simp [assignsL]
  | cons a l ih => simp [assignsL, ih]

/-- The names that a list of pieces assigns. -/
theorem assignsL_flatMap {α : Type} (f : α → List ACode) (l : List α) :
    assignsL (l.flatMap f) = l.flatMap fun a => assignsL (f a) := by
  induction l with
  | nil => simp [assignsL]
  | cons a l ih => simp [assignsL_append, ih]

/-- **An indexed name is not `x`** when its base has another stem. The condition is about two
    closed names and is decided by evaluation. -/
theorem ne_idx {x b : String} (i : ℕ) (h : stem x ≠ stem b := by decide) : x ≠ idxName b i :=
  fun he => h (by rw [he, stem_idx])

end Midfall.Proofs.Algebra.Stages
