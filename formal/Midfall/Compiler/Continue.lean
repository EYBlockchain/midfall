import Midfall.Compiler.Transcript.Saved
import Midfall.Compiler.Compare.Execution
import Midfall.Compiler.Middle.Cut

/-! Compose typed source entry and the actual parser with the algebra, opening
and final pairing proofs for the verifier method. -/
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

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {fuel : Nat}

open Midfall.Yul.Bridge (Obs WorldEq)
variable {product : PairingProduct} {gas : ExternalGas} {C : Context}
  {cd : Bytes} {s₀ s t : EvmState} {addr : U256} {o : Obs}

theorem after_parser {mem : Parser.Ram} (h : Parser.Same s t mem) : WorldEq s t := by
  unfold Parser.Same at h
  rw [h]
  simp [WorldEq]

set_option maxHeartbeats 1200000 in
theorem Released.continuation (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (he : Eligible (renderOf gi b.base.output) cd)
    (env : Parser.Env cd s) (key : Parser.Key b.base.output.out.plan s)
    (world : WorldEq s₀ s) (addr : U256) :
    Exact s₀ (At (scope (callsOf product) gas gi b.base addr) s₀ (startLocals addr) s (b.next gi))
      (LeanAccepts (renderOf gi b.base.output) keccak256 cd) := by
  let R := renderOf gi b.base.output
  have hn : R.pv.numInstances = R.cfg.numInstances := h.source.load.layout.2.1
  have hd := Parser.fields_iff h.source.common.wire he holds hc.toG1CodecLaws
  have hcall := LoweringV3.callsOf_functional product
  rw [Middle.program_eq h.toStamped]
  rcases Parser.run (c := callsOf product) (gas := gas) h.source.entry hn he holds
      hc.toG1CodecLaws env addr (tail gi b.base) h.parser.script with
    ⟨hw,W,t,ht,hs,hr,hon⟩ | ⟨hw,W,t,bs,ht,halt⟩
  · obtain ⟨ms,iw,inst,dec⟩ := hd.mp hw
    obtain ⟨x,w⟩ := Parser.recover h.toProtected hc.headline dec
    have hk := h.parser.key key hs
    have saved := h.parser.saved h.source.common.key hn key h.middle.layout.1 hc.toG1CodecLaws w hs
    exact Exact.step _ hcall hg ht (Compare.complete h holds hc.toG1CodecLaws hg W hr hon addr
      (world.trans (after_parser hs)) w (env.next hs).calldata hk saved)
  · refine Rejects.exact _ (At.reject _ hcall hg ht halt _) ?_
    rintro ⟨ms,iw,inst,dec,input,_⟩
    exact hw (hd.mpr ⟨ms,iw,inst,dec,input⟩)

set_option maxHeartbeats 1200000 in
theorem Released.runtime (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (hm : Runtime.Method cd) (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output) :
    Exact (fresh C.world cd) (Run (callsOf product) gas (b.stamped gi).1 C cd)
      (LeanAccepts (renderOf gi b.base.output) keccak256 cd) := by
  refine h.toStamped.reduce hm h0 hC hg holds hc.eipRoundtrip ?_
  dsimp only
  intro he retbuf
  refine h.continuation holds hc hg he (s := prepared gi b.base (fresh C.world cd) retbuf)
    ⟨rfl,rfl⟩
    (copied_bytes (touchMemory (fresh C.world cd) 64 32) (viewOf gi b.base))
    ?_ C.authorized
  simp [WorldEq,prepared,copied,touchMemory]

#assert_axioms after_parser [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.continuation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.runtime [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
