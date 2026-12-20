import Midfall.Compiler.Weights.Body
import Midfall.Compiler.Weights.Link

/-! End-to-end execution of the closed generated Lagrange stage for the
actual native trace. Both quotient implementations consume this same
result. Includes progress and every run with functional external gas. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {V : VEnv (Dialect c gas)} {s : EvmState} {w : Config} {p q i : Nat}
    {x xn omega base weight common value : FrR}

variable {P : PairingProduct} {env : FunEnv (Dialect (callsOf P) gas)}
    {W : VEnv (Dialect (callsOf P) gas)} {G : Type} {vk : VerifyingKey FrR G}
    {inst : Array FrR}

open Midfall.Generator.PlanNew (pn)
open Midfall.Yul.Bridge (dialect_deterministic)
open Direct.Structured (Bindings bindings)
open NativeSchedule (rows_of_parse_read)

variable {l : Vm.Plan} {pv : PlanView} {cs : Source.Table} {B : Bindings}
    {tr : Trace G} {alg : Algebra G} {g1 : G1Codec G} {xc : G}
    {t t₁ t' : Transcript}

def outVars (V : Vars) : Vars := ("lagrange_precompile_failed",0)::V

theorem stage_exec (hc : Checked vk l pv cs) (hb : Batch.HasBatch env)
    (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hxn : alg.xn = alg.x ^ vk.n)
    (hlen : (evaluations vk alg).length = NativeSchedule.evalCount vk)
    (hm : TranscriptMemory vk l tr alg s) (hv : HeaderMemory vk (config l pv) s)
    (hn : inst.size = pv.numInstances) (hi : Instances s (pv.proofLayout.proofEnd+32) inst.toList) :
    ∃ u, Run env W s (closed cs pv) (outVars W) u ∧
      AlgebraMemory vk l tr alg inst u ∧ Changed (config l pv) s u := by
  obtain ⟨u,he,hw⟩ := body_exec (W := outVars W) hr hon rfl hb hc.fits hc.domain hxn
    hc.blind hm.x hv hn hi
  refine ⟨u,?_,hw.algebra hc hlen hm,hw.frame⟩
  have hguard : Eval env (outVars W) u (yvar "success") 1 u := by
    apply Step.var
    exact hon
  rw [hc.code,Config.code]
  exact Step.seqCons (declare _ (number_eval _ _ _ 0))
    (Step.seqCons he (Step.seqCons (Opening.guard_skipped hguard (by decide) _) Step.seqNil))

theorem native_facts (hc : Checked vk l pv cs) (hok : check vk l B = true)
    (hn : inst.size = pv.numInstances)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t')) :
    alg.xn = alg.x ^ vk.n ∧ (evaluations vk alg).length = NativeSchedule.evalCount vk := by
  obtain ⟨_,hchunks,hc',hl,hs⟩ := check_ok hok
  have hi : inst.size < 2^31 := hn.symm ▸ hc.fits.size
  have rows := rows_of_parse_read g1 vk xc inst hchunks hparse hread
  have read := read_rows_of_trace hc' hi hparse hread
  exact ⟨read.power hc.domain, evaluations_length hl read ((trace_shape rows read).trans hs.symm)⟩

theorem execute (hc : Checked vk l pv cs) (hok : check vk l B = true) (hb : Batch.HasBatch env)
    (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hm : TranscriptMemory vk l tr alg s) (hv : HeaderMemory vk (config l pv) s)
    (hn : inst.size = pv.numInstances) (hi : Instances s (pv.proofLayout.proofEnd+32) inst.toList)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t')) :
    ∃ u, Run env W s (closed cs pv) (outVars W) u ∧
      AlgebraMemory vk l tr alg inst u ∧ Changed (config l pv) s u := by
  obtain ⟨hx,hl⟩ := native_facts hc hok hn hparse hread
  exact stage_exec hc hb hr hon hx hl hm hv hn hi

theorem execute_all (hc : Checked vk l pv cs) (hok : check vk l B = true) (hb : Batch.HasBatch env)
    (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hm : TranscriptMemory vk l tr alg s) (hv : HeaderMemory vk (config l pv) s)
    (hn : inst.size = pv.numInstances) (hi : Instances s (pv.proofLayout.proofEnd+32) inst.toList)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t'))
    (hg : gas.Functional) {U : VEnv (Dialect (callsOf P) gas)} {u : EvmState} {o : YulSemantics.Outcome}
    (run : ExecStmts (Dialect (callsOf P) gas) env W s (closed cs pv) U u o) :
    U = outVars W ∧ o = .normal ∧ AlgebraMemory vk l tr alg inst u ∧ Changed (config l pv) s u := by
  obtain ⟨v,he,hout⟩ := execute hc hok hb hr hon hm hv hn hi hparse hread
  obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic (LoweringV3.callsOf_functional P) hg) run he
  exact ⟨rfl,rfl,hout⟩

#assert_axioms execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

