import Midfall.Compiler.Middle.Delivered
import Midfall.Compiler.Middle.Native

/-! The actual output of Lagrange evaluation supplies the live-in
preconditions for both executable quotient proofs. Every input field is
read at its concrete byte address. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}

open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (ExecStmts FunEnv VEnv)
open Vm.Execution (vkBase ySlot)
open Weights (TranscriptMemory memory outVars)
open Solidity (scope)
open Direct.Structured (inverseFault)

variable {s u t : EvmState} {gas : ExternalGas} {product : PairingProduct}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}


structure Ready (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (x : SnapXcript r G₁)
    (s u : EvmState) : Prop where
  live : Vm.Execution.Live b.base.output.out.plan b.reads (memory u) u
  weights : Solidity.WeightsOK gi b (memory u)
  native : b.native gi (memory u) = Weights.identities gi.E.delta gi.vk x.trace x.alg
  y : memory u 0 (ySlot b.base.output.out.plan) = x.trace.y
  xval : heap u (Source.xSlot b.base.output) = frWord x.alg.x
  source : Solidity.FromRead gi x.alg
  frame : Weights.Changed (Weights.config b.base.output.out.plan (viewOf gi b.base)) s u

theorem prepare_from
    (resolved : Direct.Structured.bindings gi.vk gi.E.delta b.base.output.out.plan = some b.reads)
    (suitable : Solidity.Suitable gi b) (hc : Checked gi b)
    (hb : Weights.Batch.HasBatch f)
    (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hn : inst.size = (viewOf gi b.base).numInstances)
    (hi : Weights.Instances s ((viewOf gi b.base).proofLayout.proofEnd+32) inst.toList)
    (hm : TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : ParserLive gi.E.g1 b.base.output.out.plan x s) :
    ∃ u, Weights.Run f V s
        (Weights.closed (renderOf gi b.base.output).consts (viewOf gi b.base)) (outVars V) u ∧
      Ready gi b x s u := by
  let R := renderOf gi b.base.output
  have hh := weight_header R hc.weights hp.key hc.layout.1
  obtain ⟨u,he,ha,hf⟩ := Weights.execute hc.weights suitable.2.1 hb hr hon
    hm hh hn hi reads.parse reads.algebra
  have hsize : inst.size < 2^31 := hn.trans_lt hc.weights.fits.size
  have hl := ha.link resolved suitable.2.1 hsize reads.parse reads.algebra
  have hy : memory u 0 (ySlot b.base.output.out.plan) = x.trace.y := Weights.memory_read ha.y
  have hkey : bytesAt u (vkBase R.plan) R.pv.vk.len = R.plan.vk.bytes := by
    have hsafe := hc.weights.protect (vkBase R.plan,R.pv.vk.len) (by
      exact List.mem_cons_self)
    exact (hf.bytes hsafe).trans hp.key
  refine ⟨u,he,⟨hl.reads,?_,hkey⟩,hl.scalars.tri,hl.native,hy,ha.x,?_,hf⟩
  · rw [hy]
    exact ha.y
  · exact ⟨_,_,_,_,_,_,_,_,reads.algebra⟩

theorem prepare [DecidableEq G₂] (cert : Stamped gi m b) (hc : Checked gi b)
    (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hn : inst.size = (viewOf gi b.base).numInstances)
    (hi : Weights.Instances s ((viewOf gi b.base).proofLayout.proofEnd+32) inst.toList)
    (hm : TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : ParserLive gi.E.g1 b.base.output.out.plan x s) :
    ∃ u, Weights.Run (scope (callsOf product) gas gi b.base addr) V s
        (Weights.closed (renderOf gi b.base.output).consts (viewOf gi b.base)) (outVars V) u ∧
      Ready gi b x s u := by
  exact prepare_from cert.resolved cert.suitable hc
    (has_batch cert addr hc.weights) V hr hon reads hn hi hm hp

#assert_axioms prepare_from [propext, Classical.choice, Quot.sound] native []

#assert_axioms prepare [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

