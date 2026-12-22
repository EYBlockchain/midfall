import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Proofs.Algebra.Stages.EarlyCode

/-!
# Midfall.Proofs.Algebra.Stages.GarbageCode: taking an accepting run apart

## Purpose
The proof of `Garbage` starts from one fact: the run of all sections returned a word. To say
something about one section one must cut the run: every section but the last ends normally, and the
variables between two sections are the variables of the caller with new ones in front. This file has
the two facts, for every code. Layer: algebra (SPEC §10).

## Main definitions
* `RetFree`, `RetFreeL`: the code has no `return`.
* `declsL`: the variables that a list of statements declares at its own level.
* `Truthy`: `success` is not 0. `QuotOk`: what is needed of the quotient's part of the plan.
* `EntrySplit`: what the code before the sections does on every calldata (the statement of
  `entry_run`).

## Main statements
* `returned_split`: if `a ++ b` returned and `a` has no `return`, `a` ended normally and `b`
  returned from there.
* `next_names`: if a list of statements ends normally, the variables are the old names in the old
  order, with declared names in front.

## Proof strategy
Two structural recursions on the code, as `keepsL` (`Garbage.lean`). A block, a loop and a call give
back the caller's variables by their number, so only the code's own level counts.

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

/-- A loop of rounds that do not return does not return. -/
theorem NotRet.forIter {step : ℕ → Vars → Store → Res} :
    ∀ (n i : ℕ) (V : Vars) (σ : Store), (∀ j V' σ', j < i + n → NotRet (step j V' σ')) →
      NotRet (Midfall.Ir.forIter step n i V σ)
  | 0, _, _, _, _ => trivial
  | n + 1, i, V, σ, hs => by
      simp only [Midfall.Ir.forIter]
      have h1 := hs i V σ (by omega)
      cases he : step i V σ with
      | next V' σ' => exact NotRet.forIter n (i + 1) V' σ' fun j W τ hj => hs j W τ (by omega)
      | «leave» V' σ' => trivial
      | reject => trivial
      | returned w σ' => rw [he] at h1; exact h1

/-- One round of a loop does not return, if its two blocks do not. -/
theorem NotRet.iterStep {bodyR postR : ℕ → Vars → Store → Res} {i : ℕ} {V : Vars} {σ : Store}
    (hb : NotRet (bodyR i V σ)) (hp : ∀ V' σ', NotRet (postR i V' σ')) :
    NotRet (Midfall.Ir.iterStep bodyR postR i V σ) := by
  unfold Midfall.Ir.iterStep
  cases h : bodyR i V σ with
  | next Vb σb => exact hp Vb σb
  | «leave» Vb σb => trivial
  | reject => trivial
  | returned w σb => rw [h] at hb; exact hb

mutual
/-- A statement without `return` does not return. -/
theorem retFree_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (c : ACode) → RetFree c → ∀ V σ, NotRet (c.sem C env ω V σ)
  | .letE .., _, _, _ | .let0 _, _, _, _ | .assign .., _, _, _ | .pop _, _, _, _
  | .leave, _, _, _ | .revert0, _, _, _ | .store .., _, _, _ | .copyCd .., _, _, _
  | .copyM .., _, _, _ => trivial
  | .ret .., h, _, _ => h.elim
  | .block b, h, V, σ => (retFreeL_sem C env ω b h V σ).block
  | .ifNZ c b, h, V, σ => by
      simp only [ACode.sem]
      split
      · exact (retFreeL_sem C env ω b h V σ).block
      · trivial
  | .forN n init _ post body, h, V, σ => by
      simp only [RetFree] at h
      simp only [ACode.sem]
      have hi := retFreeL_sem C env ω init h.1 V σ
      split
      · refine (NotRet.forIter n 0 _ _ fun j W τ hj => ?_).block
        have hj' := h.2 j (by omega)
        exact NotRet.iterStep (retFreeL_sem C env ω (body j) hj'.1 W τ).block
          fun Vb σb => (retFreeL_sem C env ω (post j) hj'.2 Vb σb).block
      · exact hi.block
  | .call decl rets f args inst, h, V, σ => by
      simp only [RetFree] at h
      simp only [ACode.sem]
      split
      · trivial
      · rename_i sig _
        have hb := (retFreeL_sem C env ω inst h
          (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ))) σ).block
            (V := fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
        split
        · trivial
        · trivial
        · trivial
        · rename_i he; rw [he] at hb; exact hb
  | .withCall decl x hv e f args inst, h, V, σ => by
      simp only [RetFree] at h
      simp only [ACode.sem]
      split
      · trivial
      · rename_i sig _
        have hb := (retFreeL_sem C env ω inst h
          (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ))) σ).block
            (V := fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
        split
        · trivial
        · trivial
        · trivial
        · rename_i he; rw [he] at hb; exact hb
  | .callRevert s io, _, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · split <;> trivial
  | .callFlag s x io, _, V, σ => by
      simp only [ACode.sem]
      split <;> trivial
  | .switch e n key arm, h, V, σ => by
      simp only [RetFree] at h
      simp only [ACode.sem]
      refine (retFreeL_sem C env ω (arm (Midfall.Ir.selSw n key (e.eval env V σ)))
        (h _ ?_) V σ).block
      unfold Midfall.Ir.selSw
      cases hf : (List.range n).find? fun j => decide (BitVec.ofNat 256 (key j) =
        e.eval env V σ) with
      | none => exact le_refl n
      | some j =>
          have := List.mem_of_find?_eq_some hf
          rw [List.mem_range] at this
          exact this.le
  | .codeCopy _ _ w, _, V, σ => by
      simp only [ACode.sem]
      split <;> trivial
/-- A list of statements without `return` does not return. -/
theorem retFreeL_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (cs : List ACode) → RetFreeL cs → ∀ V σ, NotRet (semL C env ω cs V σ)
  | [], _, _, _ => trivial
  | c :: cs, h, V, σ => by
      simp only [RetFreeL] at h
      simp only [semL]
      have hc := retFree_sem C env ω c h.1 V σ
      cases he : c.sem C env ω V σ with
      | next V' σ' => exact retFreeL_sem C env ω cs h.2 V' σ'
      | «leave» V' σ' => trivial
      | reject => trivial
      | returned w σ' => rw [he] at hc; exact hc
end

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

/-! ### The names of the variables -/

/-- The variables that the statement declares at its own level: a block, a loop and a condition
    declare none. -/
def decls : ACode → List String
  | .letE x _ | .let0 x => [x]
  | .call true rets _ _ _ => rets
  | .withCall true x .. => [x]
  | _ => []

/-- The variables that a list of statements declares at its own level. -/
def declsL (cs : List ACode) : List String := cs.flatMap decls

/-- Leaving a scope with the old names behind new ones gives back the old names. -/
theorem restoreV_names {V D W : Vars} (h : W.map Prod.fst = V.map Prod.fst) :
    (restoreV V (D ++ W)) = W := by
  have hl : W.length = V.length := by simpa using congrArg List.length h
  unfold restoreV
  rw [show (D ++ W).length - V.length = D.length by simp [hl]]
  simp

/-- `V'` is the variables `V`, some with other values, behind variables with names in `N`. -/
def ExtendsBy (N : List String) (V V' : Vars) : Prop :=
  ∃ D W, V' = D ++ W ∧ W.map Prod.fst = V.map Prod.fst ∧ ∀ x ∈ D.map Prod.fst, x ∈ N

/-- After a block the names are the same. -/
theorem ExtendsBy.block {N : List String} {V V' : Vars} (h : ExtendsBy N V V') :
    ExtendsBy [] V (restoreV V V') := by
  obtain ⟨D, W, rfl, hW, -⟩ := h
  exact ⟨[], W, by rw [restoreV_names hW]; rfl, hW, fun _ h => nomatch h⟩

/-- If the run goes on, the variables extend `V`. -/
def ExtRes (N : List String) (V : Vars) : Res → Prop
  | .next V' _ => ExtendsBy N V V'
  | _ => True

/-- The same for the result of a block. -/
theorem ExtRes.block {N : List String} {V : Vars} {x : Res} (h : ExtRes N V x) :
    ExtRes [] V (blockRes V x) := by
  cases x with
  | next V' σ => exact ExtendsBy.block h
  | «leave» V' σ => trivial
  | reject => trivial
  | returned w σ => trivial

/-- The variables themselves. -/
theorem ExtendsBy.refl (N : List String) {V W : Vars} (h : W.map Prod.fst = V.map Prod.fst) :
    ExtendsBy N V W := ⟨[], W, rfl, h, fun _ h => nomatch h⟩

/-- One step after another. -/
theorem ExtendsBy.trans {N N' : List String} {V V' V'' : Vars} (h : ExtendsBy N V V')
    (h' : ExtendsBy N' V' V'') : ExtendsBy (N ++ N') V V'' := by
  obtain ⟨D, W, rfl, hW, hD⟩ := h
  obtain ⟨D', W', rfl, hW', hD'⟩ := h'
  rw [List.map_append] at hW'
  refine ⟨D' ++ W'.take D.length, W'.drop D.length, by simp, ?_, ?_⟩
  · rw [List.map_drop, hW']
    simp [hW]
  · intro x hx
    rw [List.map_append, List.mem_append, List.map_take, hW'] at hx
    rcases hx with hx | hx
    · exact List.mem_append.mpr (.inr (hD' x hx))
    · refine List.mem_append.mpr (.inl (hD x ?_))
      simpa using hx

/-- A loop whose rounds keep the names keeps them. -/
theorem ExtRes.forIter {V₀ : Vars} {step : ℕ → Vars → Store → Res} (N : List String)
    (hs : ∀ j V σ, ExtRes [] V (step j V σ)) :
    ∀ (n i : ℕ) (V : Vars) (σ : Store), ExtendsBy N V₀ V →
      ExtRes N V₀ (Midfall.Ir.forIter step n i V σ)
  | 0, _, _, _, h => h
  | n + 1, i, V, σ, h => by
      simp only [Midfall.Ir.forIter]
      have h1 := hs i V σ
      cases he : step i V σ with
      | next V' σ' =>
          rw [he] at h1
          have := h.trans h1
          rw [List.append_nil] at this
          exact ExtRes.forIter N hs n (i + 1) V' σ' this
      | «leave» V' σ' => trivial
      | reject => trivial
      | returned w σ' => trivial

/-- Assignments to several variables keep the names. -/
theorem vsetMany_names' (V : Vars) (l : List (String × U256)) :
    (l.foldl (fun acc p => vset acc p.1 p.2) V).map Prod.fst = V.map Prod.fst := by
  induction l generalizing V with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, Midfall.Ir.vset_names]

/-- One round of a loop keeps the names, if its two blocks do. -/
theorem ExtRes.iterStep {bodyR postR : ℕ → Vars → Store → Res} {i : ℕ} {V : Vars} {σ : Store}
    (hb : ExtRes [] V (bodyR i V σ)) (hp : ∀ V' σ', ExtRes [] V' (postR i V' σ')) :
    ExtRes [] V (Midfall.Ir.iterStep bodyR postR i V σ) := by
  unfold Midfall.Ir.iterStep
  cases h : bodyR i V σ with
  | next Vb σb =>
      rw [h] at hb
      have hp' := hp Vb σb
      dsimp only
      cases h' : postR i Vb σb with
      | next Vp σp => rw [h'] at hp'; exact ExtendsBy.trans hb hp'
      | «leave» Vp σp => trivial
      | reject => trivial
      | returned w σp => trivial
  | «leave» Vb σb => trivial
  | reject => trivial
  | returned w σb => trivial

mutual
/-- **The names after a statement**: the old ones, behind those that it declares. -/
theorem next_names1 (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (c : ACode) → ∀ V σ, ExtRes (decls c) V (c.sem C env ω V σ)
  | .letE x _, V, σ | .let0 x, V, σ =>
      ⟨[(x, _)], V, rfl, rfl, fun y hy => by simpa [decls] using hy⟩
  | .assign x e, V, σ => ExtendsBy.refl _ (Midfall.Ir.vset_names V x _)
  | .pop _, V, σ | .store .., V, σ | .copyCd .., V, σ | .copyM .., V, σ => ExtendsBy.refl _ rfl
  | .leave, _, _ | .revert0, _, _ | .ret .., _, _ => trivial
  | .block b, V, σ => (next_names C env ω b V σ).block
  | .ifNZ c b, V, σ => by
      simp only [ACode.sem]
      split
      · exact (next_names C env ω b V σ).block
      · exact ExtendsBy.refl _ rfl
  | .forN n init _ post body, V, σ => by
      simp only [ACode.sem]
      have hi := next_names C env ω init V σ
      split
      · rename_i Vi σi he
        rw [he] at hi
        refine (ExtRes.forIter (declsL init) (fun j W τ => ?_) n 0 Vi σi hi).block
        exact ExtRes.iterStep (next_names C env ω (body j) W τ).block
          fun Vb σb => (next_names C env ω (post j) Vb σb).block
      · exact hi.block
  | .call decl rets f args inst, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · have key : ∀ rvs : List U256, ExtendsBy (decls (.call decl rets f args inst)) V
            (if decl then rets.zip rvs ++ V else Midfall.Ir.vsetMany V rets rvs) := by
          intro rvs
          cases decl with
          | true =>
              refine ⟨rets.zip rvs, V, rfl, rfl, fun x hx => ?_⟩
              obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
              exact (List.of_mem_zip hab).1
          | false => exact ExtendsBy.refl _ (vsetMany_names' V (rets.zip rvs))
        split
        · exact key _
        · exact key _
        · trivial
        · trivial
  | .withCall decl x hv e f args inst, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · have key : ∀ v : U256, ExtendsBy (decls (.withCall decl x hv e f args inst)) V
            (if decl then (x, v) :: V else vset V x v) := by
          intro v
          cases decl with
          | true => exact ⟨[(x, v)], V, rfl, rfl, fun y hy => by simpa [decls] using hy⟩
          | false => exact ExtendsBy.refl _ (Midfall.Ir.vset_names V x v)
        split
        · exact key _
        · exact key _
        · trivial
        · trivial
  | .callRevert s io, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · split
        · exact ExtendsBy.refl _ rfl
        · trivial
  | .callFlag s x io, V, σ => by
      simp only [ACode.sem]
      split <;> exact ExtendsBy.refl _ (Midfall.Ir.vset_names V x _)
  | .switch e n key arm, V, σ => by
      simp only [ACode.sem]
      exact (next_names C env ω (arm (Midfall.Ir.selSw n key (e.eval env V σ))) V σ).block
  | .codeCopy _ _ w, V, σ => by
      simp only [ACode.sem]
      split <;> exact ExtendsBy.refl _ rfl
/-- **The names after a list of statements**: the old ones in their order, behind some of those that
    the list declares. For every run that goes on. -/
theorem next_names (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (cs : List ACode) → ∀ V σ, ExtRes (declsL cs) V (semL C env ω cs V σ)
  | [], V, σ => ExtendsBy.refl _ rfl
  | c :: cs, V, σ => by
      simp only [semL]
      have hc := next_names1 C env ω c V σ
      cases he : c.sem C env ω V σ with
      | next V' σ' =>
          rw [he] at hc
          have h2 := next_names C env ω cs V' σ'
          dsimp only
          cases he' : semL C env ω cs V' σ' with
          | next V'' σ'' => rw [he'] at h2; exact ExtendsBy.trans hc h2
          | «leave» V'' σ'' => trivial
          | reject => trivial
          | returned w σ'' => trivial
      | «leave» V' σ' => trivial
      | reject => trivial
      | returned w σ' => trivial
end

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
  writes : ∀ i, slotsWL (Midfall.Ir.toACodeL [Q.code]) (.mem "data" i) → i = slotIx p .quotientEval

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
