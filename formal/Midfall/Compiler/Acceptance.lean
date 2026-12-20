import Midfall.Compiler.Continue
import Midfall.Compiler.Wire

/-! Acceptance of caller bytes and compressed native proofs by the released source. -/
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

variable {runs : Obs → Prop} {D : Prop}

theorem Exact.unique (h : Exact s runs D) : ∃! x, runs x := by
  obtain ⟨x,r,_⟩ := h
  exact ⟨x,(r x).mpr rfl,fun y => (r y).mp⟩

theorem Exact.classify (h : Exact s runs D) (ho : runs o) :
    Yes s o ∧ D ∨ No s o ∧ ¬D := by
  obtain ⟨x,r,hx⟩ := h
  rw [(r o).mp ho]
  exact hx.imp And.symm And.symm

theorem Exact.no_iff (h : Exact s runs D) (ho : runs o) : No s o ↔ ¬D := by
  rcases h.classify ho with ⟨yes,a⟩ | ⟨no,a⟩
  · exact iff_of_false (fun hn => no_not_yes _ hn yes) (not_not_intro a)
  · exact iff_of_true no a

/-- Require termination and an affirmative result on every execution.
Getters returning the word one are outside the proof interface. -/
def SourceYes (c : ExternalCalls) (g : ExternalGas) (src : Bytes) (C : Context) (cd : Bytes) : Prop :=
  Runtime.Method cd ∧ (∃ x, Run c g src C cd x) ∧
    ∀ x, Run c g src C cd x → Yes (fresh C.world cd) x

/-- The reference is fixed before any code generation or parsing. -/
def Native (gi : GenInput r G₁ G₂ Gₜ) (π : Bytes) (u : Array (Fr r)) : Prop :=
  verifyNative (Gₜ := Gₜ) gi.E Features.solidity
    (ParamsVerifierKZG.ofParams gi.srs.g2 gi.srs.sG2) gi.vk u π = .ok ()

theorem Certified.method (h : Certified gi m art)
    (ha : LeanAccepts (renderOf gi art.output) keccak256 cd) : Runtime.Method cd := by
  obtain ⟨ms,iw,_,hd,_⟩ := ha
  refine ⟨(decodeCalldata_facts _ _ _ _ _ _ hd).1, ?_⟩
  rw [LoweringV3.cdSize_of_decodes (p := r) _ _ _ _ _ _ hd]
  exact h.common.size

theorem Released.raw (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output) (cd : Bytes) :
    SourceYes (callsOf product) gas (b.stamped gi).1 C cd ↔
    LeanAccepts (renderOf gi b.base.output) keccak256 cd := by
  constructor
  · rintro ⟨hm,⟨x,hx⟩,yes⟩
    exact ((h.runtime holds hc hg hm h0 hC).iff _ hx).mp (yes x hx)
  · intro ha
    have hm := h.source.method ha
    have he := h.runtime holds hc hg hm h0 hC
    exact ⟨hm,he.unique.exists,fun _ hx => (he.iff _ hx).mpr ha⟩

/-- Every accepting call, even one supplied directly as bytes, can be
reconstructed from an accepted compressed native proof and public inputs. -/
theorem Released.preimage (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output) (cd : Bytes) :
    SourceYes (callsOf product) gas (b.stamped gi).1 C cd ↔
      ∃ π u, u.size = gi.cfg.numInstances ∧
        LoweringV3.calldataOfV3 (renderOf gi b.base.output) π u = .ok cd ∧ Native gi π u :=
  (h.raw holds hc hg h0 hC cd).trans (h.source.preimage hc cd)

/-- All native inputs of the requested arity. Encoding success is proved
from acceptance, including the complete proof stream and its exhaustion. -/
theorem Released.native (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output)
    (π : Bytes) (u : Array (Fr r)) (hn : u.size = gi.cfg.numInstances) :
    Native gi π u ↔ ∃ cd, LoweringV3.calldataOfV3 (renderOf gi b.base.output) π u = .ok cd ∧
      SourceYes (callsOf product) gas (b.stamped gi).1 C cd := by
  simp only [h.raw holds hc hg h0 hC]
  exact h.source.transport hc.toG1CodecLaws π u hn


#assert_axioms Exact.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exact.classify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exact.no_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.native [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
