import Midfall.Compiler.Public.Semantics
import Midfall.Compiler.Interface.Certificate

/-! Top-level correctness and the consumer theorem for both Solidity lowering modes. -/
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

open Solidity (PublicAPI)
open Solidity.Interface (Initialized Deployment CallResult)

/-- Source correctness is defined on a pair of files, independent of a
compilation history. In particular, execution makes no use of the checker. -/
structure SourceCorrect (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (a : Artifact) : Prop where
  parsed : Linked gi m a
  api : ∀ {product gas}, BackendLaws gi product gas →
    PublicAPI gi a.out a.files product gas
  equivalent : ∀ {product gas C}, BackendLaws gi product gas →
    C.world.callvalue = 0 → C.Matches a.out → Equivalent gi a product gas C

theorem source (h : compile fuel gi m = some a) : SourceCorrect gi m a := by
  refine ⟨linked h,?_,fun {_ _ _} => equivalent h⟩
  intro p g laws
  obtain ⟨hr,he⟩ := released h
  rw [he]
  exact hr.publicAPI laws.precompiles laws.codec laws.functional

/-- Every successfully compiled artifact has the claimed origin,
mode-specific validation and public operational semantics. -/
theorem compile_ok (h : compile fuel gi m = some a) :
    InputOK gi ∧ Provenance fuel gi m a ∧ ValidFor fuel gi m a ∧ SourceCorrect gi m a :=
  ⟨input h,provenance h,valid h,source h⟩

theorem checkFiles_iff : checkFiles fuel gi m files = true ↔
    ∃ a, compile fuel gi m = some a ∧ a.files = files ∧ SourceCorrect gi m a := by
  constructor
  · intro h
    obtain ⟨a,ha,hf⟩ := identity.mp h
    exact ⟨a,ha,hf,source ha⟩
  · rintro ⟨a,ha,hf,_⟩
    exact identity.mpr ⟨a,ha,hf⟩

omit [DecidableEq G₂] in
theorem SourceCorrect.initialized (h : SourceCorrect gi m a) (laws : BackendLaws gi product gas)
    {args : Bytes} {bid : U256} (hi : Initialized a.files product gas W addr args bid C) :
    Deployment gi a.out a.files product gas W addr args bid C ∧
    Equivalent gi a product gas C :=
  let d := (h.api laws).initialized hi
  ⟨d,h.equivalent laws d.value d.key⟩

omit [DecidableEq G₂] in
theorem SourceCorrect.deploy (h : SourceCorrect gi m a) (laws : BackendLaws gi product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let c := Constructor.context a.out W addr
    Deployment gi a.out a.files product gas W addr (wordToBytesBE addr) a.out.out.model.buildId c ∧
    Equivalent gi a product gas c :=
  h.initialized laws ((h.api laws).deploy hw ha).toInitialized

/-- The consumer starts from the actual files on disk and a typed input.
The proof constructs an initialized context from both constructors. -/
theorem checked_execution (h : checkFiles fuel gi m files = true)
    (laws : BackendLaws gi product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ a C, compile fuel gi m = some a ∧ a.files = files ∧
      Deployment gi a.out files product gas W addr (wordToBytesBE addr) a.out.out.model.buildId C ∧
      (∀ cd, cd.size < 2^36 → CallResult a.out C cd (Run (callsOf product) gas files.1 C cd)
        (LeanAccepts (a.render gi) keccak256 cd)) ∧
      Equivalent gi a product gas C := by
  obtain ⟨a,hc,rfl,hs⟩ := checkFiles_iff.mp h
  obtain ⟨d,eq⟩ := hs.deploy laws hw ha
  exact ⟨a,_,hc,rfl,d,fun _ => (hs.api laws).calls d.key,eq⟩

/-- Direct statement with the pinned native verifier visible. The
same initialized context works for every proof and every byte string. -/
theorem certified_compiler (h : compile fuel gi m = some a)
    (laws : BackendLaws gi product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let params := ParamsVerifierKZG.ofParams gi.srs.g2 gi.srs.sG2
    ∃ C, Deployment gi a.out a.files product gas W addr (wordToBytesBE addr)
        a.out.out.model.buildId C ∧
      (∀ cd, Runtime.Method cd →
        Exact (fresh C.world cd) (Run (callsOf product) gas a.files.1 C cd)
          (LeanAccepts (a.render gi) keccak256 cd)) ∧
      (∀ π u, u.size = gi.cfg.numInstances →
        (verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok () ↔
          ∃ cd, a.encode gi π u = .ok cd ∧ SourceYes (callsOf product) gas a.files.1 C cd)) ∧
      (∀ cd, SourceYes (callsOf product) gas a.files.1 C cd ↔
        ∃ π u, u.size = gi.cfg.numInstances ∧ a.encode gi π u = .ok cd ∧
          verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok ()) := by
  obtain ⟨d,eq⟩ := (source h).deploy laws hw ha
  exact ⟨_, d, eq.runtime, eq.native, eq.caller⟩


#assert_axioms source [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms SourceCorrect.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms SourceCorrect.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms certified_compiler [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
