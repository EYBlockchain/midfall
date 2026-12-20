import Midfall.Compiler.Codegen.Execution

/-! A single source compiler theorem for all supported inline targets. -/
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

/-- What is certified about the final bytes. No compiler success,
template equality or execution equivalence is a hypothesis of this
predicate. Setup and backend requirements are separate. -/
structure Correct (gi : GenInput r G₁ G₂ Gₜ) (target : Target) (a : Artifact) : Prop where
  input : Release.InputOK gi
  mode : a.bundle.base.mode = target.mode
  layout : Solidity.callLayout gi = some a.out.out.plan.proofLayout
  grammar : Scope.Checked a.files
  memory : Permissions.MemorySafe a.out.out.plan.vk.runtimeBytes a.files.1
  source : ∀ {product gas}, BackendLaws gi product gas →
    Scope.SourceAPI gi a.out a.files product gas
  semantics : ∀ {product gas C}, BackendLaws gi product gas →
    C.world.callvalue = 0 → C.Matches a.out → Execution gi a product gas C

theorem correct (h : generate fuel gi target = some a) : Correct gi target a := by
  obtain ⟨i,m,l⟩ := typed h
  exact ⟨i,m,l,scope h,memory h,fun {_ _} => named h,fun {_ _ _} => execute h⟩

theorem certified_compiler (h : generate fuel gi target = some a) :
    Produced fuel gi a target ∧ Correct gi target a := ⟨produced h,correct h⟩

theorem emit_iff : emit fuel gi target = some files ↔
    ∃ a, generate fuel gi target = some a ∧ a.files = files ∧
      Produced fuel gi a target ∧ Correct gi target a := by
  rw [emit,Option.map_eq_some_iff]
  exact ⟨fun ⟨a,h,e⟩ => ⟨a,h,e,certified_compiler h⟩,fun ⟨a,h,e,_⟩ => ⟨a,h,e⟩⟩

/-- Pointwise theorem for a consumer holding only the request and the
two source byte arrays. The checks determine their artifact uniquely. -/
theorem check_exact : check fuel gi target files = true ↔
    ∃! a, generate fuel gi target = some a ∧ a.files = files ∧
      Produced fuel gi a target ∧ Correct gi target a := by
  rw [check,decide_eq_true_eq,emit_iff]
  constructor
  · rintro ⟨a,h,e,cert⟩
    exact ⟨a,⟨h,e,cert⟩,fun _ q => Option.some.inj (q.1.symm.trans h)⟩
  · exact ExistsUnique.exists

/-- One deployment and a particular key account are shared by all calls.
The named-source relation is an operational interpretation of the supplied
bytes. It does not use the input key, the compiler or the native verifier. -/
theorem check_files (h : check fuel gi target files = true) (laws : BackendLaws gi product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let params := ParamsVerifierKZG.ofParams gi.srs.g2 gi.srs.sG2
    ∃ a C, generate fuel gi target = some a ∧ a.files = files ∧ Correct gi target a ∧
      Deployment gi a.out files product gas W addr (wordToBytesBE addr)
        a.out.out.model.buildId C ∧
      (∀ cd, Runtime.Method cd → Exact (fresh C.world cd)
        (Run (callsOf product) gas files.1 C cd) (LeanAccepts (a.render gi) keccak256 cd)) ∧
      (∀ π u, u.size = gi.cfg.numInstances →
        (verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok () ↔
          ∃ cd, a.encode gi π u = .ok cd ∧ Accepts product gas files.1 C cd)) ∧
      (∀ cd, Accepts product gas files.1 C cd ↔
        ∃ π u, u.size = gi.cfg.numInstances ∧ a.encode gi π u = .ok cd ∧
          verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok ()) ∧
      (∀ π u cd, a.encode gi π u = .ok cd →
        Exact (fresh C.world cd) (Run (callsOf product) gas files.1 C cd)
          (verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok ())) := by
  obtain ⟨a,hg,rfl⟩ := check_iff.mp h
  obtain ⟨d,e⟩ := deploy hg laws hw ha
  exact ⟨a,_,hg,rfl,correct hg,d,e.verifier,e.native,e.caller,e.encoded⟩

theorem agreement (hx : generate fuel gi target = some x)
    (hy : generate budget gi other = some y) (laws : BackendLaws gi product gas)
    (xi : Initialized x.files product gas W addr args bid X)
    {W' : ExecEnv} {addr' bid' : U256} {args' : Bytes}
    (yi : Initialized y.files product gas W' addr' args' bid' Y) :
    (∀ π u, x.encode gi π u = y.encode gi π u) ∧
    (∀ cd, Accepts product gas x.files.1 X cd ↔ Accepts product gas y.files.1 Y cd) ∧
    (∀ cd, Runtime.Method cd → ∀ ox oy,
      Run (callsOf product) gas x.files.1 X cd ox → Run (callsOf product) gas y.files.1 Y cd oy →
      (Yes (fresh X.world cd) ox ↔ Yes (fresh Y.world cd) oy) ∧
      (No (fresh X.world cd) ox ↔ No (fresh Y.world cd) oy)) := by
  obtain ⟨_,_,enc,same⟩ := common hx hy
  have q := (installed hx laws xi).2
  have d := (installed hy laws yi).2
  refine ⟨enc,fun cd => (q.decoded cd).trans ((same cd).trans (d.decoded cd).symm),?_⟩
  intro cd hm ox oy hox hoy
  have ex := q.verifier cd hm
  have ey := d.verifier cd hm
  exact ⟨(ex.iff _ hox).trans ((same cd).trans (ey.iff _ hoy).symm),
    (ex.no_iff hox).trans ((same cd).not.trans (ey.no_iff hoy).symm)⟩


#assert_axioms correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms emit_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms agreement [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
