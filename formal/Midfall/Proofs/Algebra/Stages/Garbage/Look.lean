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
* `look_next`: **if `x` is not in `assignsL cs`, a run of `cs` that goes on keeps `x`**.
* `look_block`: the same for a block of which only the inner run is known.
* `ne_idx`: an indexed name differs from every name with another stem.

## Proof strategy
Induction on the code. A block drops the variables that it declared; by `next_names` they are
among the names of the code, so `x` is not one of them, and its value is that of the outer
variable.

## Assumptions
None.

## Not covered
Code that ends with `leave`: no section has one at its own level.

## References
`Midfall/Ir/Code.lean` (`assignsL`); `Stages/GarbageCode.lean` (`next_names`).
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

/-- One round of a loop. -/
theorem SameLook.iterStep {x : String} {bodyR postR : ℕ → Vars → Store → Res} {i : ℕ} {V : Vars}
    {σ : Store} (hb : SameLook x V (bodyR i V σ))
    (hp : ∀ V' σ', SameLook x V' (postR i V' σ')) :
    SameLook x V (Midfall.Ir.iterStep bodyR postR i V σ) := by
  unfold Midfall.Ir.iterStep
  cases h : bodyR i V σ with
  | next Vb σb =>
      rw [h] at hb
      have hp' := hp Vb σb
      dsimp only
      cases h' : postR i Vb σb with
      | next Vp σp => rw [h'] at hp'; exact Eq.trans hp' hb
      | «leave» Vp σp => trivial
      | reject => trivial
      | returned w σp => trivial
  | «leave» Vb σb => trivial
  | reject => trivial
  | returned w σb => trivial

/-- All rounds of a loop. -/
theorem SameLook.forIter {x : String} {V₀ : Vars} {step : ℕ → Vars → Store → Res} :
    ∀ (n i : ℕ) (V : Vars) (σ : Store), look V x = look V₀ x →
      (∀ j V' σ', j < i + n → SameLook x V' (step j V' σ')) →
      SameLook x V₀ (Midfall.Ir.forIter step n i V σ)
  | 0, _, _, _, h, _ => h
  | n + 1, i, V, σ, h, hs => by
      simp only [Midfall.Ir.forIter]
      have h1 := hs i V σ (by omega)
      cases he : step i V σ with
      | next V' σ' =>
          rw [he] at h1
          exact SameLook.forIter n (i + 1) V' σ' (Eq.trans h1 h) fun j W τ hj => hs j W τ (by omega)
      | «leave» V' σ' => trivial
      | reject => trivial
      | returned w σ' => trivial

mutual
/-- **A statement keeps every variable that it does not name as assigned.** -/
theorem sameLook1 (C : Ctx) (env : ExecEnv) (ω : Oracle) (x : String) :
    (c : ACode) → x ∉ c.assigns → ∀ V σ, SameLook x V (c.sem C env ω V σ)
  | .letE y _, h, V, σ | .let0 y, h, V, σ => by
      simp only [ACode.assigns, List.mem_singleton] at h
      simp only [ACode.sem, SameLook]
      rw [Midfall.Ir.look_cons, ite_eq_right (Ne.symm h)]
  | .assign y e, h, V, σ => by
      simp only [ACode.assigns, List.mem_singleton] at h
      exact Midfall.Ir.look_vset_ne V y x _ (Ne.symm h)
  | .pop _, _, _, _ | .store .., _, _, _ | .copyCd .., _, _, _ | .copyM .., _, _, _ => rfl
  | .leave, _, _, _ | .revert0, _, _, _ | .ret .., _, _, _ => trivial
  | .block b, h, V, σ => by
      simp only [ACode.assigns] at h
      exact (sameLookL C env ω x b h V σ).block (next_names C env ω b V σ)
        fun hx => h (declsL_sub b hx)
  | .ifNZ c b, h, V, σ => by
      simp only [ACode.assigns] at h
      simp only [ACode.sem]
      split
      · exact (sameLookL C env ω x b h V σ).block (next_names C env ω b V σ)
          fun hx => h (declsL_sub b hx)
      · rfl
  | .forN n init _ post body, h, V, σ => by
      simp only [ACode.assigns, List.mem_append, List.mem_flatMap, List.mem_range, not_or,
        not_exists, not_and] at h
      simp only [ACode.sem]
      have hi := sameLookL C env ω x init h.1 V σ
      have hn := next_names C env ω init V σ
      have hd : x ∉ declsL init := fun hx => h.1 (declsL_sub init hx)
      split
      · rename_i Vi σi he
        rw [he] at hi hn
        have hr := SameLook.forIter (x := x) (V₀ := V) (step := Midfall.Ir.iterStep
            (fun i W τ => blockRes W (semL C env ω (body i) W τ))
            fun i W τ => blockRes W (semL C env ω (post i) W τ)) n 0 Vi σi hi fun j W τ hj => by
          have hj' := h.2 j (by omega)
          exact SameLook.iterStep
            ((sameLookL C env ω x (body j) hj'.1 W τ).block (next_names C env ω (body j) W τ)
              fun hx => hj'.1 (declsL_sub (body j) hx))
            fun W' τ' => (sameLookL C env ω x (post j) hj'.2 W' τ').block
              (next_names C env ω (post j) W' τ') fun hx => hj'.2 (declsL_sub (post j) hx)
        refine hr.block (N := declsL init) ?_ hd
        exact ExtRes.forIter (declsL init) (fun j W τ =>
          ExtRes.iterStep (next_names C env ω (body j) W τ).block
            fun Vb σb => (next_names C env ω (post j) Vb σb).block) n 0 Vi σi hn
      · exact hi.block hn hd
  | .call decl rets f args inst, h, V, σ => by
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
  | .withCall decl y hv e f args inst, h, V, σ => by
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
  | .callRevert s io, _, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · split
        · rfl
        · trivial
  | .callFlag s y io, h, V, σ => by
      simp only [ACode.assigns, List.mem_singleton] at h
      simp only [ACode.sem]
      split <;> exact Midfall.Ir.look_vset_ne V y x _ (Ne.symm h)
  | .switch e n key arm, h, V, σ => by
      simp only [ACode.assigns, List.mem_flatMap, List.mem_range, not_exists, not_and] at h
      simp only [ACode.sem]
      have h' := h _ (Nat.lt_succ_of_le
        (Midfall.Proofs.Lowering.selSw_le n key (e.eval env V σ)))
      exact (sameLookL C env ω x _ h' V σ).block (next_names C env ω _ V σ)
        fun hx => h' (declsL_sub _ hx)
  | .codeCopy _ _ w, _, V, σ => by
      simp only [ACode.sem]
      split <;> rfl
/-- **Code keeps every variable that it does not name as assigned**, on every run that goes on. -/
theorem sameLookL (C : Ctx) (env : ExecEnv) (ω : Oracle) (x : String) :
    (cs : List ACode) → x ∉ assignsL cs → ∀ V σ, SameLook x V (semL C env ω cs V σ)
  | [], _, _, _ => rfl
  | c :: cs, h, V, σ => by
      simp only [assignsL, List.mem_append, not_or] at h
      simp only [semL]
      have hc := sameLook1 C env ω x c h.1 V σ
      cases he : c.sem C env ω V σ with
      | next V' σ' =>
          rw [he] at hc
          have h2 := sameLookL C env ω x cs h.2 V' σ'
          dsimp only
          cases he' : semL C env ω cs V' σ' with
          | next V'' σ'' => rw [he'] at h2; exact Eq.trans h2 hc
          | «leave» V'' σ'' => trivial
          | reject => trivial
          | returned w σ'' => trivial
      | «leave» V' σ' => trivial
      | reject => trivial
      | returned w σ' => trivial
end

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
