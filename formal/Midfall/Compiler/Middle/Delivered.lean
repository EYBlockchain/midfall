import Midfall.Compiler.Middle.Transfer
import Midfall.Compiler.Middle.Key
import Midfall.Compiler.Opening.Projection

/-! Connect the concrete quotient outputs and every preserved parser
value to the native multipoint opening state, with exact key bytes for
the final pairing. -/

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


variable {s u t : EvmState} {es : Direct.Terms r}

structure Delivered (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (x : SnapXcript r G₁)
    (es : Direct.Terms r) (s u t : EvmState) : Prop extends Opening.Frame s t where
  live : Opening.Live gi.E.g1 P.g₁ gi.vk b.base.output x.trace x.alg es (tailOf x.r) u t
  key : bytesAt t (pn b.base.output.out.plan.memory.vkMptr) b.base.output.out.plan.vk.len =
    b.base.output.out.plan.vk.bytes
  g2 : bytesAt t (Opening.header b.base.output.out.plan .g2Base) 256 = gi.encG2 P.g₂
  negSG2 : bytesAt t (Opening.header b.base.output.out.plan .negSG2Base) 256 =
    gi.encG2 (renderOf gi b.base.output).sG2gen⁻¹

theorem deliver_values (key : LoweringV3.PayloadAgrees (renderOf gi b.base.output)) (hc : Checked gi b)
    (hr : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hd : Parser.Dimensions gi.vk (renderOf gi b.base.output).nSets x)
    (hm : Weights.TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : ParserLive gi.E.g1 b.base.output.out.plan x s)
    (hf : Preserves b.base.output (Weights.config b.base.output.out.plan (viewOf gi b.base)) s t)
    (hu : Opening.Frame u t)
    (hq : Solidity.QuotientValues b.base.output t x.alg x.trace.y es) :
    Delivered gi b x es s u t := by
  have ht := hp.transfer hd hc.layout hf
  have hk := key_data (renderOf gi b.base.output) key ht.key hc.layout.1
  have ha := Opening.retained hr.algebra
  obtain ⟨hx,he⟩ := kept_evals hd hc.layout hf hm
  refine ⟨hf.toFrame,?_,ht.key,hk.g2,hk.negSG2⟩
  refine ⟨hq,hu,hx,he,hk.omega,hk.omegaInv,hk.base,hk.fixed,hk.sigma,ht.advice,
    ?_,?_,?_,?_,?_,ht.limbs,ht.x1,ht.x2,ht.x3,ht.x4,ht.fCom,ht.pi,ht.offset,ht.qEvals,hd.sets⟩
  · rw [ha.lookups_eq]; exact ht.multiplicities
  · rw [ha.products_eq]; exact ht.products
  · rw [ha.lookups_eq]; exact ht.helpers
  · rw [ha.lookups_eq]; exact ht.accumulators
  · rw [ha.trash_eq]; exact ht.trash

theorem deliver [DecidableEq G₂] (cert : Stamped gi m b) (hc : Checked gi b)
    (hr : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hd : Parser.Dimensions gi.vk (renderOf gi b.base.output).nSets x)
    (hm : Weights.TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : ParserLive gi.E.g1 b.base.output.out.plan x s)
    (hw : Weights.Changed (Weights.config b.base.output.out.plan (viewOf gi b.base)) s u)
    (hq : Solidity.Quotient b.base.output u t x.alg x.trace.y es) :
    Delivered gi b x es s u t := by
  exact deliver_values cert.source.common.key hc hr hd hm hp (preserves hw hq)
    (by rw [hq.state]; exact ⟨Midfall.Yul.Bridge.WorldEq.refl u,rfl,rfl⟩) hq.values

#assert_axioms deliver_values [propext, Classical.choice, Quot.sound] native []
#assert_axioms deliver [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

