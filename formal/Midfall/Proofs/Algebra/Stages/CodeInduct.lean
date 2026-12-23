import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Lowering.Inv

/-!
# Midfall.Proofs.Algebra.Stages.CodeInduct: one induction over the meaning of code

## Purpose
Several facts of the algebra proof (SPEC §10) say of every run of some code that its result has a
property: a slot the code does not write keeps its word (`keepsL`, `Garbage.lean`), a variable it
does not assign keeps its value (`sameLookL`, `Garbage/Look.lean`), code without `return` does not
return (`retFreeL_sem`, `GarbageCode.lean`), calm code goes on (`calmL_sem`, `Lagrange/Calm.lean`).
They differ only in the property of the code and in the property of the result. This file has the
induction once, with the two properties as parameters (`CodeInv`): the four facts are instances.
It also has the names of the variables after a run (`next_names`), which the induction uses where a
block ends. Layer: algebra (SPEC §10).

## Main definitions
* `decls`, `declsL`: the variables that code declares at its own level.
* `ExtendsBy N V V'`, `ExtRes N V r`: the variables after a run are the old names behind names in
  `N`.
* `Flat c`: the statement has no statements in it.
* `CodeInv C env ω S SL R`: **what a property `R` of runs must satisfy to hold of all code with the
  property `S`** (`SL` for lists): one field per case of the induction.

## Main statements
* `next_names`: if a list of statements ends normally, the variables are the old names in the old
  order, with declared names in front.
* `CodeInv.holds`, `CodeInv.holdsL`: **the induction**: such an `R` holds of every run of a
  statement with `S`, and of a list with `SL`.

## Proof strategy
Structural recursion on the code. The loop is `forIter` of `iterStep`: two inductions on the number
of rounds, with the fields `nil` and `seq`. Where a block ends (`blockRes`), the field `exit` gets
the names after the inner run (`next_names`).

## Assumptions
None.

## Not covered
Properties whose code side changes along a list (as the names of `next_names`, which grow with each
declaration): `next_names` is its own induction.

## References
`Midfall/Ir/Sem.lean` (`ACode.sem`, `semL`, `blockRes`, `iterStep`, `forIter`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Ir (ACode Ctx Oracle Res Store Vars semL blockRes restoreV vset fnEnv)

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
theorem ExtRes.forIter {V₀ : Vars} {step : Nat → Vars → Store → Res} (N : List String)
    (hs : ∀ j V σ, ExtRes [] V (step j V σ)) :
    ∀ (n i : Nat) (V : Vars) (σ : Store), ExtendsBy N V₀ V →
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
theorem ExtRes.iterStep {bodyR postR : Nat → Vars → Store → Res} {i : Nat} {V : Vars} {σ : Store}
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


/-! ### The induction -/

/-- **The statement has no statements in it**: it is not a block, a condition, a loop, a call or a
    switch. -/
def Flat : ACode → Prop
  | .block _ | .ifNZ .. | .forN .. | .call .. | .withCall .. | .switch .. => False
  | _ => True

/-- **What a property of runs must satisfy to hold of all code**, by one induction over the code.

    `S c`, `SL cs`: a property of the statement `c` and of the list `cs`, read off the code (as
    `RetFree`, or `¬ slotsW · k`). `R V σ r`: a property of the result `r` of a run from the
    variables `V` and the store `σ`. The fields are the cases of the induction: how `S` passes to
    the parts of a statement (`cons` … `switch`), how `R` composes (`nil`, `seq`, `exit`), and the
    statements without parts (`leaf`) and the calls, whose results the instance computes. -/
structure CodeInv (C : Ctx) (env : ExecEnv) (ω : Oracle) (S : ACode → Prop)
    (SL : List ACode → Prop) (R : Vars → Store → Res → Prop) : Prop where
  /-- A list: its first statement and the rest. -/
  cons : ∀ {c : ACode} {cs : List ACode}, SL (c :: cs) → S c ∧ SL cs
  /-- A block: its body. -/
  block : ∀ {b : List ACode}, S (.block b) → SL b
  /-- A condition: its body. -/
  ifNZ : ∀ {e : Midfall.Ir.AExpr} {b : List ACode}, S (.ifNZ e b) → SL b
  /-- A loop: its `init` block, and the two blocks of every round. -/
  forN : ∀ {n : Nat} {init : List ACode} {e : Midfall.Ir.AExpr} {post body : Nat → List ACode},
    S (.forN n init e post body) → SL init ∧ ∀ j < n, SL (body j) ∧ SL (post j)
  /-- A switch: every arm. -/
  arms : ∀ {e : Midfall.Ir.AExpr} {n : Nat} {key : Nat → Nat} {arm : Nat → List ACode},
    S (.switch e n key arm) → ∀ j ≤ n, SL (arm j)
  /-- A run that did nothing. -/
  nil : ∀ V σ, R V σ (.next V σ)
  /-- A run that went on to `V'`, `σ'`, then a run from there. -/
  seq : ∀ {V : Vars} {σ : Store} {V' : Vars} {σ' : Store} {r : Res},
    R V σ (.next V' σ') → R V' σ' r → R V σ r
  /-- The end of a scope opened at `V`, after code `L` with the property `SL`, whose run declared
      names of `declsL L` (`next_names`). -/
  exit : ∀ {L : List ACode} {V : Vars} {σ : Store} {r : Res}, SL L → R V σ r →
    ExtRes (declsL L) V r → R V σ (blockRes V r)
  /-- A statement without parts. -/
  leaf : ∀ c : ACode, Flat c → S c → ∀ V σ, R V σ (c.sem C env ω V σ)
  /-- A call, from the property of its body's run, if the body has `SL`. -/
  call : ∀ {d : Bool} {rets : List String} {f : String} {args : List Midfall.Ir.AExpr}
    {inst : List ACode} {V : Vars} {σ : Store}, S (.call d rets f args inst) →
    (SL inst → ∀ Vf, R Vf σ (blockRes Vf (semL C env ω inst Vf σ))) →
    R V σ ((ACode.call d rets f args inst).sem C env ω V σ)
  /-- A helper call inside an expression, in the same way. -/
  withCall : ∀ {d : Bool} {x h : String} {e : Midfall.Ir.AExpr} {f : String}
    {args : List Midfall.Ir.AExpr} {inst : List ACode} {V : Vars} {σ : Store},
    S (.withCall d x h e f args inst) →
    (SL inst → ∀ Vf, R Vf σ (blockRes Vf (semL C env ω inst Vf σ))) →
    R V σ ((ACode.withCall d x h e f args inst).sem C env ω V σ)

namespace CodeInv
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {S : ACode → Prop} {SL : List ACode → Prop}
  {R : Vars → Store → Res → Prop}

/-- One round of a loop: its body, then its post block. -/
theorem iterStep (h : CodeInv C env ω S SL R) {bodyR postR : Nat → Vars → Store → Res} {i : Nat}
    {V : Vars} {σ : Store} (hb : R V σ (bodyR i V σ)) (hp : ∀ V' σ', R V' σ' (postR i V' σ')) :
    R V σ (Midfall.Ir.iterStep bodyR postR i V σ) := by
  unfold Midfall.Ir.iterStep
  cases e : bodyR i V σ with
  | next Vb σb => rw [e] at hb; exact h.seq hb (hp Vb σb)
  | «leave» Vb σb => rw [e] at hb; exact hb
  | reject => rw [e] at hb; exact hb
  | returned w σb => rw [e] at hb; exact hb

/-- All rounds of a loop, each of which has the property from where it starts. -/
theorem forIter (h : CodeInv C env ω S SL R) {step : Nat → Vars → Store → Res} :
    ∀ (n i : Nat) (V : Vars) (σ : Store), (∀ j V' σ', j < i + n → R V' σ' (step j V' σ')) →
      R V σ (Midfall.Ir.forIter step n i V σ)
  | 0, _, V, σ, _ => h.nil V σ
  | n + 1, i, V, σ, hs => by
      -- Strategy: the first round; if it goes on, `seq` with the other rounds.
      simp only [Midfall.Ir.forIter]
      have h1 := hs i V σ (by omega)
      cases e : step i V σ with
      | next V' σ' =>
          rw [e] at h1
          exact h.seq h1 (forIter h n (i + 1) V' σ' fun j W τ hj => hs j W τ (by omega))
      | «leave» V' σ' => rw [e] at h1; exact h1
      | reject => rw [e] at h1; exact h1
      | returned w σ' => rw [e] at h1; exact h1

mutual
/-- **The induction, for a statement**: a property of runs with the fields of `CodeInv` holds of
    every run of a statement with the property `S`, from every start. -/
theorem holds (h : CodeInv C env ω S SL R) :
    (c : ACode) → S c → ∀ V σ, R V σ (c.sem C env ω V σ)
  -- Strategy: one case per statement. A statement with parts runs them inside a scope: the parts by
  -- `holdsL`, the end of the scope by `exit`; the others are `leaf`.
  | .block b, hc, V, σ =>
      h.exit (h.block hc) (holdsL h b (h.block hc) V σ) (next_names C env ω b V σ)
  | .ifNZ e b, hc, V, σ => by
      simp only [ACode.sem]
      split
      · exact h.exit (h.ifNZ hc) (holdsL h b (h.ifNZ hc) V σ) (next_names C env ω b V σ)
      · exact h.nil V σ
  | .forN n init e post body, hc, V, σ => by
      -- Strategy: the `init` block, then the rounds (`forIter`, `iterStep`), each of whose two
      -- blocks ends with `exit`; the names after the rounds are those after `init`.
      obtain ⟨hi, hb⟩ := h.forN hc
      simp only [ACode.sem]
      have r := holdsL h init hi V σ
      have x := next_names C env ω init V σ
      split
      · rename_i Vi σi he
        rw [he] at r x
        refine h.exit hi (h.seq r (h.forIter n 0 Vi σi fun j W τ hj => ?_))
          (ExtRes.forIter (declsL init) (fun j W τ => ExtRes.iterStep
            (next_names C env ω (body j) W τ).block
            fun Vb σb => (next_names C env ω (post j) Vb σb).block) n 0 Vi σi x)
        have hj := hb j (by omega)
        exact h.iterStep
          (h.exit hj.1 (holdsL h (body j) hj.1 W τ) (next_names C env ω (body j) W τ))
          fun W' τ' =>
            h.exit hj.2 (holdsL h (post j) hj.2 W' τ') (next_names C env ω (post j) W' τ')
      · exact h.exit hi r x
  | .call d rets f args inst, hc, V, σ =>
      h.call hc fun hi Vf => h.exit hi (holdsL h inst hi Vf σ) (next_names C env ω inst Vf σ)
  | .withCall d x hv e f args inst, hc, V, σ =>
      h.withCall hc fun hi Vf => h.exit hi (holdsL h inst hi Vf σ) (next_names C env ω inst Vf σ)
  | .switch e n key arm, hc, V, σ => by
      have ha := h.arms hc _ (Midfall.Proofs.Lowering.selSw_le n key (e.eval env V σ))
      exact h.exit ha (holdsL h _ ha V σ) (next_names C env ω _ V σ)
  | .letE x e, hc, V, σ => h.leaf (.letE x e) trivial hc V σ
  | .let0 x, hc, V, σ => h.leaf (.let0 x) trivial hc V σ
  | .assign x e, hc, V, σ => h.leaf (.assign x e) trivial hc V σ
  | .store a reg i e, hc, V, σ => h.leaf (.store a reg i e) trivial hc V σ
  | .copyCd a reg i e w, hc, V, σ => h.leaf (.copyCd a reg i e w) trivial hc V σ
  | .copyM a reg i e reg' i' w, hc, V, σ => h.leaf (.copyM a reg i e reg' i' w) trivial hc V σ
  | .revert0, hc, V, σ => h.leaf .revert0 trivial hc V σ
  | .leave, hc, V, σ => h.leaf .leave trivial hc V σ
  | .callRevert s io, hc, V, σ => h.leaf (.callRevert s io) trivial hc V σ
  | .callFlag s x io, hc, V, σ => h.leaf (.callFlag s x io) trivial hc V σ
  | .ret a reg i, hc, V, σ => h.leaf (.ret a reg i) trivial hc V σ
  | .codeCopy a b w, hc, V, σ => h.leaf (.codeCopy a b w) trivial hc V σ
  | .pop e, hc, V, σ => h.leaf (.pop e) trivial hc V σ
/-- **The induction, for a list**: the property holds of every run of a list with `SL`. -/
theorem holdsL (h : CodeInv C env ω S SL R) :
    (cs : List ACode) → SL cs → ∀ V σ, R V σ (Midfall.Ir.semL C env ω cs V σ)
  | [], _, V, σ => h.nil V σ
  | c :: cs, hcs, V, σ => by
      obtain ⟨hc, hr⟩ := h.cons hcs
      simp only [Midfall.Ir.semL]
      have h1 := holds h c hc V σ
      cases e : c.sem C env ω V σ with
      | next V' σ' => rw [e] at h1; exact h.seq h1 (holdsL h cs hr V' σ')
      | «leave» V' σ' => rw [e] at h1; exact h1
      | reject => rw [e] at h1; exact h1
      | returned w σ' => rw [e] at h1; exact h1
end

end CodeInv

end Midfall.Proofs.Algebra.Stages
