import Midfall.Compiler.Public.Profile
import Midfall.Compiler.Interface.Contract

/-! Semantic obligations for the exact source pair and its public proof interface. -/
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

/-- These are the only assumptions on the external execution environment.
The gas oracle belongs to unmetered Yul evaluation. -/
structure BackendLaws (gi : GenInput r G₁ G₂ Gₜ) (product : PairingProduct)
    (gas : ExternalGas) : Prop where
  precompiles : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product
  codec : LoweringV3.G1CodecLawsV3 gi.E.g1
  functional : gas.Functional

/-- Recognition is required on the executable files themselves. The
right sides of the equalities come from a plan and typed emitters. -/
structure Linked (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (a : Artifact) : Prop where
  grammar : Scope.Checked a.files
  permissions : Permissions.Checked a.out.out.plan.vk.runtimeBytes a.files.1
  mode : a.bundle.base.mode = m
  key : Source.key a.files.2 = some (Source.Key.ast a.out.out.plan.vk)
  constructor : Constructor.validate gi a.files.1 = true
  verifier : ∃ v, Source.verifier a.files.1 = some v ∧ Source.pins a.out v ∧
    v.first = abiGuardBlock a.out.out.model ∧
    v.second = a.bundle.stampedMain gi ∧
    ∀ address, v.body address = a.bundle.stampedProgram gi address

theorem linked (h : compile fuel gi m = some a) : Linked gi m a := by
  obtain ⟨hr,he⟩ := released h
  refine ⟨grammar h,permissions h,hr.source.mode,?_,?_,?_⟩
  · rw [he]
    exact (Source.Key.checked (Constructor.stamp_key hr.toStamped)).2
  · rw [he]
    exact hr.constructorValid
  · rw [he]
    exact hr.emitted

def Artifact.encode (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact)
    (π : Bytes) (u : Array (Fr r)) := LoweringV3.calldataOfV3 (a.render gi) π u

/-- A verifier success and failure are both terminal and preserve the
world. The artifact's own source bytes, supplied key and call data
determine the operational relation. -/
structure Equivalent (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact)
    (product : PairingProduct) (gas : ExternalGas) (C : Context) : Prop where
  runtime : ∀ cd, Runtime.Method cd →
    Exact (fresh C.world cd) (Run (callsOf product) gas a.files.1 C cd)
      (LeanAccepts (a.render gi) keccak256 cd)
  decoded : ∀ cd, SourceYes (callsOf product) gas a.files.1 C cd ↔
    LeanAccepts (a.render gi) keccak256 cd
  native : ∀ π u, u.size = gi.cfg.numInstances →
    (Native gi π u ↔ ∃ cd, a.encode gi π u = .ok cd ∧
      SourceYes (callsOf product) gas a.files.1 C cd)
  caller : ∀ cd, SourceYes (callsOf product) gas a.files.1 C cd ↔
    ∃ π u, u.size = gi.cfg.numInstances ∧ a.encode gi π u = .ok cd ∧ Native gi π u
  encoded : ∀ π u cd, a.encode gi π u = .ok cd →
    (Native gi π u ↔ SourceYes (callsOf product) gas a.files.1 C cd)
  failed : ∀ π u e, u.size = gi.cfg.numInstances → a.encode gi π u = .error e →
    ¬Native gi π u

theorem equivalent (h : compile fuel gi m = some a) (laws : BackendLaws gi product gas)
    (h0 : C.world.callvalue = 0) (hC : C.Matches a.out) : Equivalent gi a product gas C := by
  obtain ⟨hr,he⟩ := released h
  obtain ⟨hp,hc,hg⟩ := laws
  constructor
  · rw [he]
    exact fun _ hm => hr.runtime hp hc hg hm h0 hC
  · rw [he]
    exact hr.raw hp hc hg h0 hC
  · rw [he]
    exact hr.native hp hc hg h0 hC
  · rw [he]
    exact hr.preimage hp hc hg h0 hC
  · rw [he]
    exact fun _ _ _ => hr.encoded hp hc hg h0 hC
  · exact fun _ _ _ hn he => hr.source.encoding_error hc.toG1CodecLaws hn he

omit [DecidableEq G₂] in
theorem Equivalent.complete (h : Equivalent gi a product gas C) (hm : Runtime.Method cd) :
    (∃! o, Run (callsOf product) gas a.files.1 C cd o) ∧
    ∀ o, Run (callsOf product) gas a.files.1 C cd o →
      (Yes (fresh C.world cd) o ∧ LeanAccepts (a.render gi) keccak256 cd ∨
       No (fresh C.world cd) o ∧ ¬LeanAccepts (a.render gi) keccak256 cd) :=
  ⟨(h.runtime cd hm).unique,fun _ ho => (h.runtime cd hm).classify ho⟩

omit [DecidableEq G₂] in
theorem wrong_arity (h : u.size ≠ gi.cfg.numInstances) :
    ¬∃ cd, a.encode gi π u = .ok cd := by
  rintro ⟨_,he⟩
  exact h (Solidity.arity he)


#assert_axioms linked [propext, Classical.choice, Quot.sound] native []
#assert_axioms equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Equivalent.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms wrong_arity [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
