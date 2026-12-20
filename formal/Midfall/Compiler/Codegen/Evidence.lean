import Midfall.Compiler.Codegen.Input

/-! What a checked receipt states about exactly the bytes in hand. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Codegen

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Release (Artifact Files)
open Lean (Json toJson)

open Midfall.Yul Midfall.Instances Midfall.Assumptions YulSemantics.EVM
open Solidity (Mode Context Exact fresh)
open Scope.Lookup (Run Deployment Initialized)
open Release
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))



variable {j : Job} {a : Artifact} {b : Receipt} {x y : Pinned.Request}
  {W : ExecEnv} {addr : U256} {C : Context} {args : Bytes} {bid : U256}


/-- The ceremony receipt contains exactly the two-pair query whose
affirmative result is the explicit hypothesis of its source theorem. -/
def Frame (j : Job) (b : Receipt) : Prop :=
  match j.profile with
  | .publicTest => b.pairing = none
  | .ceremony =>
    Ceremony.frameOf j.input = b.pairing ∧ ∃ f, b.pairing = some f ∧
      f.size = 768 ∧ Backend.product f = true

/-- All reported fields are recomputed. The semantic statements use the
typed plan recovered from the request, not decoded JSON. -/
structure Evidence (j : Job) (b : Receipt) (x : Pinned.Request) (a : Artifact) : Prop where
  input : b.input = j.input
  meaning : j.Denotes x
  frame : Frame j b
  generated : Codegen.generate j.fuel x.input j.target = some a
  sources : b.files = a.files
  key : b.runtime = a.out.out.plan.vk.runtimeBytes
  plan : Report.manifest j (details x) a = some b.manifest
  assembly : Report.inspection a = some b.assembly
  history : Produced j.fuel x.input a j.target
  certificate : Correct x.input j.target a

theorem Evidence.unique {a' : Artifact} (h : Evidence j b x a) (h' : Evidence j b y a') :
    x = y ∧ a = a' := by
  obtain rfl := h.meaning.unique h'.meaning
  exact ⟨rfl,Option.some.inj (h.generated.symm.trans h'.generated)⟩

theorem Evidence.api (h : Evidence j b x a) :
    Scope.SourceAPI x.input a.out b.files Backend.product Backend.gas := by
  rw [h.sources]
  exact h.certificate.source (Pinned.laws x)

theorem Evidence.checked (h : Evidence j b x a) : Codegen.check j.fuel x.input j.target b.files = true :=
  (Codegen.files_iff h.generated).mpr h.sources

theorem Evidence.deploy (h : Evidence j b x a) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let ctx := Constructor.context a.out W addr
    Deployment x.input a.out b.files Backend.product Backend.gas W addr
      (wordToBytesBE addr) a.out.out.model.buildId ctx ∧
    Execution x.input a Backend.product Backend.gas ctx := by
  rw [h.sources]
  exact Codegen.deploy h.generated (Pinned.laws x) hw ha

theorem Evidence.after (h : Evidence j b x a)
    (hi : Initialized b.files Backend.product Backend.gas W addr args bid C) :
    Deployment x.input a.out b.files Backend.product Backend.gas W addr args bid C ∧
      Execution x.input a Backend.product Backend.gas C := by
  rw [h.sources] at hi ⊢
  exact installed h.generated (Pinned.laws x) hi

theorem Evidence.iff_native (h : Evidence j b x a)
    (hi : Initialized b.files Backend.product Backend.gas W addr args bid C) :
    (∀ π u, u.size = x.instances →
      (x.verify π u = .ok () ↔ ∃ cd, a.encode x.input π u = .ok cd ∧
        Accepts Backend.product Backend.gas b.files.1 C cd)) ∧
    (∀ cd, Accepts Backend.product Backend.gas b.files.1 C cd ↔
      ∃ π u, u.size = x.instances ∧ a.encode x.input π u = .ok cd ∧
        x.verify π u = .ok ()) ∧
    (∀ π u cd, a.encode x.input π u = .ok cd → Exact (fresh C.world cd)
      (Run (callsOf Backend.product) Backend.gas b.files.1 C cd) (x.verify π u = .ok ())) := by
  have e := (h.after hi).2
  rw [h.sources]
  exact ⟨e.native,e.caller,e.encoded⟩


#assert_axioms Evidence.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.iff_native [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
