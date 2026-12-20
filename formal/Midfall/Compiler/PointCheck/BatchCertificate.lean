import Midfall.Compiler.PointCheck.BatchSemantics
import Midfall.Compiler.PointCheck.BatchOriginal
import Midfall.Compiler.PointCheck.BatchGas

/-! Equivalence of the two IVC point preflights under the honest external
relations. Both programs run from the same arbitrary state. On success
they reach identical full states after copying the key payload, including
the return buffer and high-water mark. On failure each reverts without
data and without changing the world. The model assumes sufficient gas.
This is a local Yul proof, independent of the Solidity compiler. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck.IVCBatch

open Midfall Midfall.Lowering
open YulSemantics (Step EvalExpr ExecStmt ExecStmts FunEnv VEnv)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic failResp)
open Midfall.Yul (PairingProduct g1MsmValidInput g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open BatchLayout

variable {product : PairingProduct} {gas : ExternalGas}
  (funs : FunEnv (Dialect (callsOf product) gas))
  (V : VEnv (Dialect (callsOf product) gas))
  {s t : EvmState} {cd : Bytes}


abbrev Runs (s : EvmState) (b : Block) (t : EvmState) (o : YulSemantics.Outcome) :=
  ExecStmts (Dialect (callsOf product) gas) funs V s (code b) V t o

/-- Neither a validity hypothesis nor a witness of a plan is required. -/
theorem equivalent (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256) :
    (All cd positions ∧ ∃ a b,
      Runs funs V s original a .normal ∧ Runs funs V s batched b .normal ∧
      ∀ n, 5440 ≤ n → ∀ off bs, loadKey n off bs a = loadKey n off bs b) ∨
    (¬All cd positions ∧ ∃ a b,
      Runs funs V s original (reverted a) .halt ∧ Runs funs V s batched (reverted b) .halt ∧
      Yul.Bridge.WorldEq s a ∧ Yul.Bridge.WorldEq s b) := by
  by_cases hg : All cd positions
  · obtain ⟨a,ha,frame,ret⟩ := original_success funs V hc hn hg
    refine .inl ⟨hg,a,finished s,ha,success funs V hc hn hg,?_⟩
    intro n h off bs
    rw [finished_erased s h,← ret]
    exact frame.erased (n := n) (by omega) off bs
  · obtain ⟨b,hb,hb'⟩ := failure funs V hc hn hg
    cases run_original funs V hc hn with
    | pass good _ _ => exact (hg good).elim
    | fail _ ha frame => exact .inr ⟨hg,_,b,ha,hb,frame.world,hb'⟩

/-- Under deterministic external gas, quantify over every possible run,
including local environments and outcomes. -/
theorem normal_iff (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hg : gas.Functional) :
    (∃ W a, ExecStmts (Dialect (callsOf product) gas) funs V s (code original) W a .normal) ↔
    (∃ W b, ExecStmts (Dialect (callsOf product) gas) funs V s (code batched) W b .normal) := by
  have det := dialect_deterministic (calls_functional product) hg
  rcases equivalent funs V hc hn with ⟨_,a,b,ha,hb,_⟩ | ⟨_,a,b,ha,hb,_,_⟩
  · exact iff_of_true ⟨V,a,ha⟩ ⟨V,b,hb⟩
  · constructor
    · rintro ⟨_,_,h⟩
      have := (ExecStmts.det det h ha).2.2
      contradiction
    · rintro ⟨_,_,h⟩
      have := (ExecStmts.det det h hb).2.2
      contradiction

/-- At the actual key load, successful runs give the very same state.
This includes the encoded infinity in the returndata buffer. -/
theorem copied_eq (hc : s.env.calldata = cd.data.toList) (hn : cd.size < 2^256)
    (hg : gas.Functional) {pv : PlanView} (hm : Matches pv) {a b : EvmState}
    {W W' : VEnv (Dialect (callsOf product) gas)}
    (ha : ExecStmts (Dialect (callsOf product) gas) funs V s (body pv) W a .normal)
    (hb : ExecStmts (Dialect (callsOf product) gas) funs V s (code batched) W' b .normal) :
    W = W' ∧ Solidity.copied pv a = Solidity.copied pv b := by
  rw [matches_original hm] at ha
  have det := dialect_deterministic (calls_functional product) hg
  rcases equivalent funs V hc hn with ⟨_,x,y,hx,hy,e⟩ | ⟨_,x,y,hx,_,_,_⟩
  · obtain ⟨rfl,rfl,_⟩ := ExecStmts.det det hx ha
    obtain ⟨rfl,rfl,_⟩ := ExecStmts.det det hy hb
    refine ⟨rfl,?_⟩
    have hd := hm.dst
    unfold scratch at hd
    simp only [Solidity.copied,hd]
    exact e _ hm.size 1 pv.vk.runtimeBytes.data.toList
  · have := (ExecStmts.det det ha hx).2.2
    contradiction

#assert_axioms equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms normal_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms copied_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.IVCBatch
