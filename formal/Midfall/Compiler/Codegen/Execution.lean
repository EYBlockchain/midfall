import Midfall.Compiler.Codegen.Wire

/-! Execution on parsed names, with acceptance and rejection for all successful encodings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Codegen

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Solidity (Mode Bundle Released Context Yes No Exact fresh Native)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {fuel : Nat} {b : Bundle}


open Scope.Lookup (Run Deployment Initialized)
open Release (Artifact BackendLaws Files)
variable {a x y : Artifact} {files : Files} {product : PairingProduct} {gas : ExternalGas}
  {C : Context} {W : ExecEnv} {addr : U256} {cd π : Bytes} {u : Array (Fr r)} {o : Obs}


variable {target other : Target} {budget : Nat} {X Y : Context} {args : Bytes} {bid : U256}
open Solidity.Interface (CallResult)

/-- Verifier acceptance read entirely from named Solidity execution.
The build ID and immutable getters are separate entry points. -/
def Accepts (product : PairingProduct) (gas : ExternalGas) (src : Bytes)
    (C : Context) (cd : Bytes) : Prop :=
  Runtime.Method cd ∧
    (∃ o, Run (callsOf product) gas src C cd o) ∧
    ∀ o, Run (callsOf product) gas src C cd o → Yes (fresh C.world cd) o

theorem inlining (h : Scope.Checked files) :
    Accepts product gas files.1 C cd ↔ Solidity.SourceYes (callsOf product) gas files.1 C cd := by
  rw [Accepts,Solidity.SourceYes,h.calls]

/-- One initialized verifier works for every proof, instance vector and
raw caller input. The reference is the original compressed-proof API. -/
structure Execution (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact)
    (product : PairingProduct) (gas : ExternalGas) (C : Context) : Prop where
  calls : ∀ (cd : Bytes) (value : U256), cd.size < 2^36 →
    CallResult a.out (C.withValue value) cd (Run (callsOf product) gas a.files.1 (C.withValue value) cd)
      (LeanAccepts (a.render gi) keccak256 cd)
  verifier : ∀ cd, Runtime.Method cd →
    Exact (fresh C.world cd) (Run (callsOf product) gas a.files.1 C cd)
      (LeanAccepts (a.render gi) keccak256 cd)
  decoded : ∀ cd, Accepts product gas a.files.1 C cd ↔ LeanAccepts (a.render gi) keccak256 cd
  native : ∀ π u, u.size = gi.cfg.numInstances →
    (Native gi π u ↔ ∃ cd, a.encode gi π u = .ok cd ∧ Accepts product gas a.files.1 C cd)
  caller : ∀ cd, Accepts product gas a.files.1 C cd ↔
    ∃ π u, u.size = gi.cfg.numInstances ∧ a.encode gi π u = .ok cd ∧ Native gi π u
  encoded : ∀ π u cd, a.encode gi π u = .ok cd →
    Exact (fresh C.world cd) (Run (callsOf product) gas a.files.1 C cd) (Native gi π u)
  failed : ∀ π u e, u.size = gi.cfg.numInstances → a.encode gi π u = .error e → ¬ Native gi π u

theorem execute (h : generate fuel gi target = some a) (laws : BackendLaws gi product gas)
    (h0 : C.world.callvalue = 0) (hk : C.Matches a.out) : Execution gi a product gas C := by
  have api := named h laws
  have eq := equivalent h laws h0 hk
  constructor
  · exact fun _ value hs => api.calls (hk.withValue value) hs
  · exact fun _ hm => api.runtime hm h0 hk
  · exact fun cd => (inlining api.scope).trans (eq.decoded cd)
  · intro π u hn
    simp only [inlining api.scope]
    exact eq.native π u hn
  · exact fun cd => (inlining api.scope).trans (eq.caller cd)
  · intro π u cd he
    have hm := method h laws.codec.toG1CodecLaws he
    exact (api.runtime hm h0 hk).congr _ (fun _ => Iff.rfl)
      ((eq.encoded π u cd he).trans (eq.decoded cd))
  · exact eq.failed

omit [DecidableEq G₂] in
theorem Execution.observe (h : Execution gi a product gas C) (he : a.encode gi π u = .ok cd) :
    (∃! o, Run (callsOf product) gas a.files.1 C cd o) ∧
    ∀ o, Run (callsOf product) gas a.files.1 C cd o →
      (Yes (fresh C.world cd) o ↔ Native gi π u) ∧
      (No (fresh C.world cd) o ↔ ¬ Native gi π u) :=
  let e := h.encoded π u cd he
  ⟨e.unique,fun _ ho => ⟨e.iff _ ho,e.no_iff ho⟩⟩

theorem installed (h : generate fuel gi target = some a) (laws : BackendLaws gi product gas)
    (hi : Initialized a.files product gas W addr args bid C) :
    Deployment gi a.out a.files product gas W addr args bid C ∧ Execution gi a product gas C :=
  let d := (named h laws).initialized hi
  ⟨d,execute h laws d.value d.key⟩

theorem deploy (h : generate fuel gi target = some a) (laws : BackendLaws gi product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let ctx := Constructor.context a.out W addr
    Deployment gi a.out a.files product gas W addr (wordToBytesBE addr) a.out.out.model.buildId ctx ∧
      Execution gi a product gas ctx :=
  installed h laws ((named h laws).deploy hw ha).toInitialized


#assert_axioms inlining [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Execution.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
