import Midfall.Compiler.Accumulator.PcsFrame
import Midfall.Compiler.Opening.Execute

/-! Connect the extra memory frame to the same native transcript,
post-quotient memory and inverse helper used by Opening.execute_pcs.
Only a successful target run can reach the accumulator batching step. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)


open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering.Stage
open Opening (tailOf)
open Solidity (Bundle)
variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {s t u : EvmState}


variable {gi : GenInput r G G₂ Gₜ} {b : Bundle} {x : SnapXcript r G}
    {ms : List (Msg FrR G)} {inst : Array FrR} {es : Direct.Terms r}
    {t₁ t₂ t₃ : Transcript}

set_option maxHeartbeats 900000 in
theorem Carry.pcs
    (safe : pcsCheck gi.vk b.base.output b.reads ((renderOf gi b.base.output).slice .pcs) = true)
    (ok : Opening.check gi.vk b.base.output b.reads ((renderOf gi b.base.output).slice .pcs) = true)
    (hc : G1CodecLaws gi.E.g1)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product) (hg : gas.Functional)
    (hn : inst.size < 2^31)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hv : Opening.Live gi.E.g1 P.g₁ gi.vk b.base.output x.trace x.alg es (tailOf x.r) u s)
    (hi : Opening.HasInverse f (Opening.scratch b.base.output.out.plan))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (he : ExecStmts (Dialect (callsOf product) gas) f V s
      ((renderOf gi b.base.output).slice .pcs) V t .normal) :
    Carry b.base.output.out.plan s t := by
  obtain ⟨p,out,gs,hrun,hkeep⟩ := pcsChecked safe
  obtain ⟨_,hp⟩ := Opening.checked ok
  have hand := hp.counts hn reads.parse reads.algebra
  let pub := Weights.publicValue gi.vk x.alg.x x.alg.xn inst
  let ι := p.inputs gi.vk b.base.output gi.E.g1 s pub (tailOf x.r)
  have hmem : Opening.ScalarMemory ι.scalar s pub (tailOf x.r) := Opening.full_memory _ _ _ _ _
  have ht := Opening.tokens hp.addresses hand hv.evaluations hmem
  have hd := hand.lengths hp.addresses ht
  have hpoints := Opening.point_facts hc hp.addresses hand hd hv
  refine Carry.of_run hg ?_ (Opening.ready hp.addresses hand hpoints hv pub p) hrun hkeep he
  exact ⟨Opening.prepared_context hp.addresses hv pub p,
    Opening.Curve.of_holds (P := P) hc holds,hi,hr,hon⟩

#assert_axioms Carry.pcs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

