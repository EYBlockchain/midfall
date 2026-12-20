import Midfall.Compiler.Scope.Variables
import Midfall.Compiler.Scope.Derivation

/-!
Compatibility of validated contexts with the operational scope rules.
Function entry binds precisely the parameters and results. Blocks
restore the enclosing names on every exit. Sequential and loop-init
bindings agree with the checker at normal continuation points.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

open Midfall.LoweringV3.LagrangeBlock (Step.sres_names Code.boundNames)

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

variable {f : FunEnv (machine L c gas)} {V W : VEnv (machine L c gas)}
  {start final : EvmState} {out : Outcome} {vars : Names}

theorem Ctx.after_functions (γ : Ctx) (s : S) :
    (γ.after s).functions = γ.functions := by cases s <;> rfl

theorem Ctx.afterAll_functions (γ : Ctx) (b : Body) :
    (γ.afterAll b).functions = γ.functions := by
  induction b generalizing γ with
  | nil => rfl
  | cons s b ih => exact (ih (γ.after s)).trans (γ.after_functions s)

theorem Line.after (h : Line γ s u) : γ.after s = γ.after u := by cases h <;> rfl

theorem Spine.afterAll (h : Spine γ a b) : γ.afterAll a = γ.afterAll b := by
  induction a generalizing γ b with
  | nil => cases h;rfl
  | cons s a ih =>
    cases h with
    | cons hh ht =>
      simp only [Ctx.afterAll,List.foldl_cons]
      rw [← hh.after]
      exact ih ht

theorem Spine.projections (h : Spine γ a b) : prototypes a = prototypes b := by
  induction a generalizing γ b with
  | nil => cases h;rfl
  | cons s a ih =>
    cases h with
    | cons hh ht =>
      have he := ih ht
      unfold prototypes at he ⊢
      cases hh <;> simp only [List.filterMap_cons,he]

theorem Region.projections (h : Region γ a b) : prototypes a = prototypes b := by
  cases h with | block _ hs => exact hs.projections

theorem Region.enter (h : Region γ a b) (hf : signatures f = γ.functions) :
    signatures (hoist (machine L c gas) b :: f) = (γ.enter a).functions := by
  rw [signatures_hoist,hf,← h.projections]
  rfl

theorem return_names {D : Dialect} [DecidableEq D.Value] {f : FunEnv D} {V W : VEnv D}
    {x : Code D.Op} {s t : D.State} (he : Step D f V s x (.sres W t out))
    (hn : Midfall.LoweringV3.LagrangeBlock.Code.boundNames x = []) :
    W.map Prod.fst = V.map Prod.fst := by
  obtain ⟨extra,hv,hb⟩ := Midfall.LoweringV3.LagrangeBlock.Step.sres_names he rfl
  have hd : extra = [] := by
    cases extra with
    | nil => rfl
    | cons x rest =>
      have hx := hb x List.mem_cons_self
      rw [hn] at hx
      contradiction
  rw [hv,hd,List.nil_append]

theorem continuation (hl : V.map Prod.fst = γ.vars)
    (he : ExecStmt (machine L c gas) f V start s W final .normal) :
    W.map Prod.fst = (γ.after s).vars := by
  cases s <;> try exact (return_names he (by simp [Midfall.LoweringV3.LagrangeBlock.Code.boundNames])).trans hl
  cases he with
  | letZero =>
    simp [Ctx.after,bindZeros,Function.comp_def,hl]
  | letVal _ hn =>
    rw [List.map_append,List.map_fst_zip hn.symm.le,hl]
    rfl

theorem continued (hl : V.map Prod.fst = γ.vars)
    (he : ExecStmts (machine L c gas) f V start a W final .normal) :
    W.map Prod.fst = (γ.afterAll a).vars := by
  induction a generalizing γ V start with
  | nil => cases he;exact hl
  | cons s a ih =>
    cases he with
    | seqCons hh ht => exact ih (continuation hl hh) ht
    | seqStop _ hn => contradiction

theorem Region.continued (h : Region γ a b) (hl : V.map Prod.fst = γ.vars)
    (he : ExecStmts (machine L c gas) f V start b W final .normal) :
    W.map Prod.fst = (γ.afterAll a).vars := by
  cases h with
  | block _ hs =>
    have heq : ∀ (xs : Body), ((γ.enter a).afterAll xs).vars = (γ.afterAll xs).vars := by
      suffices hh : ∀ (xs : Body) (p q : Ctx), p.vars = q.vars →
          (p.afterAll xs).vars = (q.afterAll xs).vars from fun xs => hh xs _ _ rfl
      intro xs
      induction xs with
      | nil => exact fun _ _ hv => hv
      | cons s xs ih =>
        intro p q hv
        exact ih (p.after s) (q.after s) (by cases s <;> simp [Ctx.after,hv])
    rw [← heq,hs.afterAll,heq]
    exact Scope.continued hl he

theorem block_exit (he : ExecStmt (machine L c gas) f V start (.block a) W final out) :
    W.map Prod.fst = V.map Prod.fst := return_names he (by simp [Midfall.LoweringV3.LagrangeBlock.Code.boundNames])

theorem function_entry (D : Dialect) {vs : List D.Value} {ps : Names}
    (rs : Names) (hn : vs.length = ps.length) :
    (ps.zip vs ++ bindZeros D rs).map Prod.fst = ps ++ rs := by
  rw [List.map_append,List.map_fst_zip hn.symm.le]
  simp [bindZeros,Function.comp_def]

theorem function_exit {vs : List U256} {ps rs : Names} (hn : vs.length = ps.length)
    (he : ExecStmt (machine L c gas) f (ps.zip vs ++ bindZeros (machine L c gas) rs)
      start (.block a) W final out) :
    W.map Prod.fst = ps ++ rs ∧ ∀ x ∈ rs, ∃ v, VEnv.get W x = some v := by
  have hx := (block_exit he).trans (function_entry _ _ hn)
  refine ⟨hx,?_⟩
  intro x hm
  obtain ⟨v,_,hv⟩ := local_found (V := W)
    (show x ∈ W.map Prod.fst by rw [hx];exact List.mem_append.mpr (Or.inr hm))
  exact ⟨v,hv⟩

#assert_axioms Spine.afterAll [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms continuation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Region.continued [propext, Classical.choice, Quot.sound] native []
#assert_axioms block_exit [propext, Classical.choice, Quot.sound] native []
#assert_axioms function_exit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

