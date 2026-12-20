import Midfall.Compiler.Public.Correct

/-! Agreement from two independent compiler successes or two checked file pairs. -/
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

open Solidity.Interface (Deployment Initialized)

/-- Only the wire projection and acceptance must agree. Each generated
key is installed in its own world. Failure data can be mode-specific. -/
structure Agreement (gi : GenInput r G₁ G₂ Gₜ) (x y : Artifact)
    (product : PairingProduct) (gas : ExternalGas) (X Y : Context) : Prop where
  layout : x.out.out.plan.proofLayout = y.out.out.plan.proofLayout
  fingerprint : x.out.fingerprint = y.out.fingerprint
  encode : ∀ π u, x.encode gi π u = y.encode gi π u
  raw : ∀ cd,
    (SourceYes (callsOf product) gas x.files.1 X cd ↔ LeanAccepts (x.render gi) keccak256 cd) ∧
    (LeanAccepts (x.render gi) keccak256 cd ↔ LeanAccepts (y.render gi) keccak256 cd) ∧
    (LeanAccepts (y.render gi) keccak256 cd ↔ SourceYes (callsOf product) gas y.files.1 Y cd)
  qvm : Equivalent gi x product gas X
  direct : Equivalent gi y product gas Y

variable {X Y : Context} {budget : Nat}

theorem independent (hx : compile fuel gi .qvm = some x)
    (hy : compile budget gi .direct = some y) (laws : BackendLaws gi product gas)
    (hx₀ : X.world.callvalue = 0) (hx₁ : X.Matches x.out)
    (hy₀ : Y.world.callvalue = 0) (hy₁ : Y.Matches y.out) :
    Agreement gi x y product gas X Y := by
  have hi := common_layout hx hy
  obtain ⟨enc,acc⟩ := same_calls _ hi
  have q := equivalent hx laws hx₀ hx₁
  have d := equivalent hy laws hy₀ hy₁
  exact ⟨hi.layout,same_fingerprint hx hy,enc,
    fun cd => ⟨q.decoded cd,acc cd,(d.decoded cd).symm⟩,q,d⟩

omit [DecidableEq G₂] in
theorem Agreement.same (h : Agreement gi x y product gas X Y) (cd : Bytes) :
    SourceYes (callsOf product) gas x.files.1 X cd ↔ SourceYes (callsOf product) gas y.files.1 Y cd :=
  let e := h.raw cd
  e.1.trans (e.2.1.trans e.2.2)

omit [DecidableEq G₂] in
theorem Agreement.verdict (h : Agreement gi x y product gas X Y) (hm : Runtime.Method cd)
    {u v : Obs} (hu : Run (callsOf product) gas x.files.1 X cd u)
    (hv : Run (callsOf product) gas y.files.1 Y cd v) :
    (Yes (fresh X.world cd) u ∧ Yes (fresh Y.world cd) v) ∨
    (No (fresh X.world cd) u ∧ No (fresh Y.world cd) v) := by
  have aa := (h.raw cd).2.1
  have right := h.direct.runtime cd hm
  rcases (h.qvm.runtime cd hm).classify hu with ⟨yes,d⟩ | ⟨no,d⟩
  · exact Or.inl ⟨yes,(right.iff _ hv).mpr (aa.mp d)⟩
  · exact Or.inr ⟨no,(right.no_iff hv).mpr (aa.not.mp d)⟩

theorem initialized {W₁ W₂ : ExecEnv} {a₁ a₂ id₁ id₂ : U256} {args₁ args₂ : Bytes}
    (hx : compile fuel gi .qvm = some x) (hy : compile budget gi .direct = some y)
    (laws : BackendLaws gi product gas)
    (ix : Initialized x.files product gas W₁ a₁ args₁ id₁ X)
    (iy : Initialized y.files product gas W₂ a₂ args₂ id₂ Y) :
    Agreement gi x y product gas X Y :=
  let q := ((source hx).api laws).initialized ix
  let d := ((source hy).api laws).initialized iy
  independent hx hy laws q.value q.key d.value d.key

theorem both (hx : compile fuel gi .qvm = some x) (hy : compile budget gi .direct = some y)
    (laws : BackendLaws gi product gas) {W₁ W₂ : ExecEnv} {a₁ a₂ : U256}
    (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃ X Y,
      Deployment gi x.out x.files product gas W₁ a₁ (wordToBytesBE a₁) x.out.out.model.buildId X ∧
      Deployment gi y.out y.files product gas W₂ a₂ (wordToBytesBE a₂) y.out.out.model.buildId Y ∧
      Agreement gi x y product gas X Y := by
  have q := ((source hx).api laws).deploy hw₁ ha₁
  have d := ((source hy).api laws).deploy hw₂ ha₂
  exact ⟨_,_,q,d,independent hx hy laws q.value q.key d.value d.key⟩

theorem checkPair {qvm direct : Files} (hq : checkFiles fuel gi .qvm qvm = true)
    (hd : checkFiles budget gi .direct direct = true) (laws : BackendLaws gi product gas)
    {W₁ W₂ : ExecEnv} {a₁ a₂ : U256} (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃ x y X Y, compile fuel gi .qvm = some x ∧ compile budget gi .direct = some y ∧
      x.files = qvm ∧ y.files = direct ∧
      Initialized qvm product gas W₁ a₁ (wordToBytesBE a₁) x.out.out.model.buildId X ∧
      Initialized direct product gas W₂ a₂ (wordToBytesBE a₂) y.out.out.model.buildId Y ∧
      Agreement gi x y product gas X Y := by
  obtain ⟨x,hx,rfl⟩ := identity.mp hq
  obtain ⟨y,hy,rfl⟩ := identity.mp hd
  obtain ⟨X,Y,q,d,e⟩ := both hx hy laws hw₁ hw₂ ha₁ ha₂
  exact ⟨x,y,X,Y,hx,hy,rfl,rfl,q.toInitialized,d.toInitialized,e⟩


#assert_axioms independent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agreement.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agreement.verdict [propext, Classical.choice, Quot.sound] native []
#assert_axioms initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms both [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkPair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
