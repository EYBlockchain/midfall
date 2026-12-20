import Midfall.Compiler.Middle.Interface
import Midfall.Compiler.Weights.Execution

/-! Resolve batch inversion inside the real top-level environment. The
guarded and stamped parsers keep this environment by their scope lemmas. -/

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


open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail preBlock_of_facts)
open Weights.Batch (HasBatch hasBatch_of_generated)
open Midfall.Yul.Bridge (Dialect)
open Solidity (top scope)

variable {c : ExternalCalls} {gas : ExternalGas}

set_option maxRecDepth 16384 in
theorem batch_lookup (hp : PfxFacts R) (addr : U256) (rest : Source.Body)
    (hgas : ∃ n, R.consts.lookup "MODEXP_GAS" = some n) :
    HasBatch (top c gas (R.preBlock addr ++ rest)) := by
  rw [preBlock_of_facts hp]
  obtain ⟨n,hn⟩ := hgas
  exact hasBatch_of_generated (parent := top c gas ((pfxHead R addr ++ R.helpers ++ pfxTail) ++ rest))
    (by kernel_rfl) hn

theorem has_batch [DecidableEq G₂] (h : Stamped gi m b) (addr : U256)
    (hc : Weights.Checked gi.vk b.base.output.out.plan (viewOf gi b.base)
      (renderOf gi b.base.output).consts) :
    HasBatch (scope c gas gi b.base addr) := batch_lookup h.source.entry addr _ hc.gas

#assert_axioms batch_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms has_batch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

