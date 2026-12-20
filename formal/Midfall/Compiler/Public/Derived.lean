import Midfall.Compiler.Public.Both

/-! Reuse the byte transport after independently verified source transformations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Release

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Solidity (Mode Bundle Released Context Run Yes No Exact SourceYes fresh Native)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {fuel : Nat} {b : Bundle}

variable {a x y : Artifact} {files : Files} {product : PairingProduct} {gas : ExternalGas}
  {C : Context} {W : ExecEnv} {addr : U256} {cd π : Bytes} {u : Array (Fr r)} {o : Obs}

/-- Interface for alternative lowerings of the same request. The encoding,
native schedule and output are still the ones validated by the generator.
A replacement verifier must independently prove the complete API for its
own executable bytes. -/
theorem of_publicAPI (hc : Solidity.Certified gi m a.bundle.base)
    (laws : BackendLaws gi product gas)
    (api : Solidity.PublicAPI gi a.out a.files product gas)
    (h0 : C.world.callvalue = 0) (hC : C.Matches a.out) :
    Equivalent gi a product gas C := by
  have raw : ∀ cd, SourceYes (callsOf product) gas a.files.1 C cd ↔
      LeanAccepts (a.render gi) keccak256 cd := by
    intro cd
    constructor
    · rintro ⟨hm,⟨o,ho⟩,yes⟩
      exact ((api.runtime hm h0 hC).iff _ ho).mp (yes _ ho)
    · intro hd
      have hm := hc.method hd
      have h := api.runtime hm h0 hC
      exact ⟨hm,h.unique.exists,fun _ ho => (h.iff _ ho).mpr hd⟩
  refine ⟨fun _ hm => api.runtime hm h0 hC,raw,?_,?_,?_,?_⟩
  · intro π u hn
    simp only [raw]
    exact hc.transport laws.codec.toG1CodecLaws π u hn
  · intro cd
    exact (raw cd).trans (hc.preimage laws.codec cd)
  · intro π u cd he
    rw [raw]
    exact native_iff_leanAccepts_of_encoded _ hc.common.wire laws.codec.toG1CodecLaws
      (Solidity.arity he) he
  · exact fun _ _ _ hn he => hc.encoding_error laws.codec.toG1CodecLaws hn he

theorem equivalent_of_api {ref : Artifact} (h : compile fuel gi m = some ref)
    (he : ref.bundle = a.bundle) (laws : BackendLaws gi product gas)
    (api : Solidity.PublicAPI gi a.out a.files product gas)
    (h0 : C.world.callvalue = 0) (hC : C.Matches a.out) :
    Equivalent gi a product gas C :=
  of_publicAPI (he ▸ (released h).1.source) laws api h0 hC

theorem replacement (h : compile fuel gi m = some a) (laws : BackendLaws gi product gas)
    (api : Solidity.PublicAPI gi a.out files product gas)
    (h0 : C.world.callvalue = 0) (hC : C.Matches a.out) :
    Equivalent gi (a.withFiles files) product gas C :=
  of_publicAPI (released h).1.source laws api h0 hC

theorem replacement_after (h : compile fuel gi m = some a) (laws : BackendLaws gi product gas)
    (api : Solidity.PublicAPI gi a.out files product gas) {args : Bytes} {id : U256}
    (init : Solidity.Interface.Initialized files product gas W addr args id C) :
    Equivalent gi (a.withFiles files) product gas C :=
  let c := api.initialized init
  replacement h laws api c.value c.key

theorem replacement_both {budget : Nat} {X Y : Context}
    (hx : compile fuel gi .qvm = some x) (hy : compile budget gi .direct = some y)
    (laws : BackendLaws gi product gas) (api : Solidity.PublicAPI gi y.out files product gas)
    (hx₀ : X.world.callvalue = 0) (hx₁ : X.Matches x.out)
    (hy₀ : Y.world.callvalue = 0) (hy₁ : Y.Matches y.out) :
    Agreement gi x (y.withFiles files) product gas X Y := by
  have q := independent hx hy laws hx₀ hx₁ hy₀ hy₁
  have d := replacement hy laws api hy₀ hy₁
  exact ⟨q.layout,q.fingerprint,q.encode,
    fun cd => ⟨(q.raw cd).1,(q.raw cd).2.1,(d.decoded cd).symm⟩,q.qvm,d⟩


#assert_axioms of_publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms equivalent_of_api [propext, Classical.choice, Quot.sound] native []
#assert_axioms replacement [propext, Classical.choice, Quot.sound] native []
#assert_axioms replacement_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms replacement_both [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
