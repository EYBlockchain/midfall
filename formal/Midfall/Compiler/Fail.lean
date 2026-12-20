import Midfall.Compiler.KeyHeader

/-! The shared `fail` helper, resolved in the real hoisted environment.
The declaration executes with its own argument and returns exactly the
selector in the revert buffer. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)

open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open YulSemantics (Expr Stmt)

open YulSemantics (lookupFun hoist)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)

def HasFail (f : FunEnv (Bridge.Dialect c g)) : Prop :=
  ∃ parent, lookupFun f "fail" = some (failFDecl, parent)

theorem HasFail.push {f : FunEnv (Bridge.Dialect c g)} (h : HasFail f)
    {p : Body} (h0 : hoist (Bridge.Dialect c g) p = []) :
    HasFail (hoist (Bridge.Dialect c g) p :: f) := by
  rw [h0]; exact h

theorem fail_code (err : Nat) :
    ExecStmt (Bridge.Dialect c g) funs [("sel", word err)] s (.block failFDecl.body)
      [("sel", word err)] (reject s err) .halt := by
  let V : VEnv (Bridge.Dialect c g) := [("sel", word err)]
  refine Sequence.scope (W := V) ?_ (by simp [V, YulSemantics.restore])
  refine Step.seqCons (V1 := V) (st1 := report s err) ?_ (Step.seqStop ?_ (by decide))
  · refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
      (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
        (Step.var (v := word err) rfl)) (number_eval _ _ _ 224)) (pfxOkShl ..)))
      (number_eval _ _ _ 0)) ?_)
    rfl
  · exact Step.exprStmtHalt (Step.builtinHalt (Step.argsCons (Step.argsCons Step.argsNil
      (number_eval _ _ _ 4)) (number_eval _ _ _ 0)) (pfxOkRevert ..))

theorem fail_call (h : HasFail funs) (V : VEnv (Bridge.Dialect c g)) (err : Nat) :
    ExecStmt (Bridge.Dialect c g) funs V s (.exprStmt (.call "fail" [num err])) V
      (reject s err) .halt := by
  obtain ⟨parent, hf⟩ := h
  exact Step.exprStmtHalt (Step.callHalt (Step.argsCons Step.argsNil
    (number_eval _ _ _ err)) hf rfl (fail_code parent s err))

theorem fail_if {V : VEnv (Bridge.Dialect c g)} {cond : Expr YulSemantics.EVM.Op} {cv : U256}
    {cs : Table} {name : String} {err : Nat} {t : EvmState}
    (h : HasFail funs) (hx : cs.lookup name = some err)
    (he : EvalExpr (Bridge.Dialect c g) funs V s cond (.vals [cv] t)) (hn : cv ≠ 0) :
    ExecStmt (Bridge.Dialect c g) funs V s
      (.cond cond [.exprStmt (.call "fail" [vkSite name cs])]) V (reject t err) .halt := by
  rw [show vkSite name cs = num err by simp [vkSite, hx, num]]
  refine Step.ifTrue he hn (Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore]))
  exact Sequence.cons (fail_call _ t (h.push rfl) V err)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

set_option maxRecDepth 16384 in
theorem has_fail (hp : PfxFacts R) (addr : U256) (rest : Body) :
    HasFail (top c g (R.preBlock addr ++ rest)) := by
  rw [preBlock_of_facts hp]
  exact ⟨top c g ((pfxHead R addr ++ R.helpers ++ pfxTail) ++ rest), by kernel_rfl⟩

#assert_axioms fail_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail_if [propext, Classical.choice, Quot.sound] native []
#assert_axioms has_fail [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
