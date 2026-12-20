import Midfall.Compiler.Interface.Initialization
import Midfall.Compiler.Interface.Calls
import Midfall.Compiler.Continue

/-!
The accepted source pair, from empty constructor invocation memory
to an initialized context, ABI dispatch, and the native verifier.
The transfer theorem permits a second pair parsed by the same
source checker. No constructor, linked key, or verifier execution
is supplied to the compiler as a premise.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs WorldEq Dialect)
open Midfall.CheckedGenerator.Direct (word)
open Midfall.CheckedGenerator.Source (Body Verifier)

variable {c : ExternalCalls} {gas : ExternalGas} {C : Context} {W world : ExecEnv}
  {cd src args suffix : Bytes} {v : Verifier} {out : CertOut} {o : Obs}
  {addr bid : U256} {product : PairingProduct} {res : Constructor.Result}
variable {files other : Parity.Files}
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ}

open Interface (Initialized Deployment CallResult Terminal)

/-- Subsequent public calls have their own value. -/
def Context.withValue (C : Context) (value : U256) : Context :=
  {C with world := {C.world with callvalue := value}}

theorem Context.Matches.withValue (hc : C.Matches out) (value : U256) :
    (C.withValue value).Matches out := hc

namespace PublicAPI

theorem runtimeAfter (h : PublicAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) (hm : Runtime.Method cd) :
    Exact (fresh C.world cd) (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.runtime hm (h.initialized hi).value (h.initialized hi).key

theorem gettersAfter (h : PublicAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) :
    (bytesTake cd 0 4 = some buildSelector →
      (Run (callsOf product) gas files.1 C cd o ↔ o = returns (fresh C.world cd) bid)) ∧
    (bytesTake cd 0 4 = some authorizedSelector →
      (Run (callsOf product) gas files.1 C cd o ↔ o = returns (fresh C.world cd) addr)) := by
  have d := h.initialized hi
  have hr := h.getters (cd := cd) (o := o) d.value
  rw [d.authorized] at hr
  rw [d.pinned]
  exact hr

theorem callsAfter (h : PublicAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) (hs : cd.size < 2^36) :
    CallResult out C cd (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.calls (h.initialized hi).key hs

theorem anyValue (h : PublicAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C)
    (value : U256) (hs : cd.size < 2^36) :
    CallResult out (C.withValue value) cd
      (Run (callsOf product) gas files.1 (C.withValue value) cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.calls ((h.initialized hi).key.withValue value) hs

/-- Deploy at an arbitrary canonical key address, then execute any
bounded public call. The returned deployment record includes uniqueness,
both actual constructors, the code bytes, immutable, and pinned build ID. -/
theorem execute (h : PublicAPI gi out files product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ C, Deployment gi out files product gas W addr (wordToBytesBE addr)
        out.out.model.buildId C ∧
      (∀ cd, cd.size < 2^36 → CallResult out C cd
        (Run (callsOf product) gas files.1 C cd)
        (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd)) ∧
      (∀ cd value, value ≠ 0 → ∀ o,
        Run (callsOf product) gas files.1 (C.withValue value) cd o ↔
          o = invalid (fresh (C.withValue value).world cd)) := by
  have d := h.deploy hw ha
  exact ⟨_,d,fun _ hs => h.calls d.key hs,fun _ _ hv _ => h.paid hv⟩

end PublicAPI

variable [DecidableEq G₂] {fuel : Nat} {m : Mode} {b : Bundle}

theorem Released.publicAPI (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional) :
    PublicAPI gi b.base.output (b.stamped gi) product gas := by
  obtain ⟨v,hv,hp,_⟩ := h.emitted
  have hk := Constructor.stamp_key h.toStamped
  exact ⟨⟨v,hv,hp⟩,h.constructorValid,hk,
    fun {_ _ _} => Source.Key.runs_iff hk (PointCheck.calls_functional _) hg _ _ _,
    fun {_ _ _} => Constructor.run_iff h.constructorValid holds hg,
    fun {_ _} => h.runtime holds hc hg⟩

theorem Released.externalAPI (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1) (hg : gas.Functional)
    (same : Parity.SameFiles (b.stamped gi) files) :
    PublicAPI gi b.base.output files product gas :=
  (h.publicAPI holds hc hg).transfer same

#assert_axioms PublicAPI.runtimeAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicAPI.gettersAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicAPI.callsAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicAPI.anyValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicAPI.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms Released.externalAPI [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity

