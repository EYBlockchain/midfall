import Midfall.Compiler.Acceptance
import Midfall.Compiler.Canonical

/-! Encoder errors and observational agreement across independent compilations. -/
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

variable {fuel' : Nat} {m' : Mode} {b' : Bundle} {C' : Context}
variable {π : Bytes} {u : Array (Fr r)}

/- Arity rejection is part of the encoding API, before any source invocation. -/
omit [DecidableEq G₂] in
theorem arity {out : CertOut}
    (he : LoweringV3.calldataOfV3 (renderOf gi out) π u = .ok cd) :
    u.size = gi.cfg.numInstances := by
  unfold LoweringV3.calldataOfV3 Midfall.Lowering.repackThenEncode at he
  obtain ⟨bs, _, hi⟩ := Midfall.Lowering.except_bind_ok _ _ he
  split at hi
  · contradiction
  · exact not_not.mp ‹_›

theorem Certified.encoding_error (h : Certified gi m art)
    (hc : G1CodecLaws gi.E.g1) (hn : u.size = gi.cfg.numInstances) {e : Midfall.Generator.GeneratorError}
    (he : LoweringV3.calldataOfV3 (renderOf gi art.output) π u = .error e) : ¬ Native gi π u := by
  intro ha
  obtain ⟨_,eq,_⟩ := (h.transport hc π u hn).mp ha
  rw [he] at eq
  contradiction

/-- If the caller has already encoded a proof, the actual bytes are fixed.
There is no need to assume that they passed the strict ABI decoder. -/
theorem Released.encoded (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output)
    (he : LoweringV3.calldataOfV3 (renderOf gi b.base.output) π u = .ok cd) :
    Native gi π u ↔ SourceYes (callsOf product) gas (b.stamped gi).1 C cd := by
  rw [h.raw holds hc hg h0 hC]
  exact native_iff_leanAccepts_of_encoded _ h.source.common.wire hc.toG1CodecLaws
    (arity he) he

/-- Independent checks with arbitrary fuel, separate key addresses and
different source files. The proof does not assume a paired compilation. -/
theorem Released.agreement (h : Released fuel gi m b) (h' : Released fuel' gi m' b')
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output)
    (h0' : C'.world.callvalue = 0) (hC' : C'.Matches b'.base.output) :
    let X := renderOf gi b.base.output
    let Y := renderOf gi b'.base.output
    X.plan.proofLayout = Y.plan.proofLayout ∧
    (∀ π u, LoweringV3.calldataOfV3 X π u = LoweringV3.calldataOfV3 Y π u) ∧
    (∀ cd, (SourceYes (callsOf product) gas (b.stamped gi).1 C cd ↔ LeanAccepts X keccak256 cd) ∧
      (LeanAccepts X keccak256 cd ↔ LeanAccepts Y keccak256 cd) ∧
      (LeanAccepts Y keccak256 cd ↔ SourceYes (callsOf product) gas (b'.stamped gi).1 C' cd)) := by
  have hi := h.source.interface h'.source
  obtain ⟨enc,dec⟩ := same_calls _ hi
  exact ⟨hi.layout,enc,fun cd => ⟨h.raw holds hc hg h0 hC cd,dec cd,
    (h'.raw holds hc hg h0' hC' cd).symm⟩⟩

theorem Released.same_result (h : Released fuel gi m b) (h' : Released fuel' gi m' b')
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (h0 : C.world.callvalue = 0) (hC : C.Matches b.base.output)
    (h0' : C'.world.callvalue = 0) (hC' : C'.Matches b'.base.output)
    (hm : Runtime.Method cd) {o' : Obs}
    (hx : Run (callsOf product) gas (b.stamped gi).1 C cd o)
    (hy : Run (callsOf product) gas (b'.stamped gi).1 C' cd o') :
    (Yes (fresh C.world cd) o ↔ Yes (fresh C'.world cd) o') ∧
    (No (fresh C.world cd) o ↔ No (fresh C'.world cd) o') := by
  have x := h.runtime holds hc hg hm h0 hC
  have y := h'.runtime holds hc hg hm h0' hC'
  have ie := (same_calls _ (h.source.interface h'.source)).2 cd
  exact ⟨(x.iff _ hx).trans (ie.trans (y.iff _ hy).symm),
    (x.no_iff hx).trans (ie.not.trans (y.no_iff hy).symm)⟩


#assert_axioms arity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.encoding_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.same_result [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
