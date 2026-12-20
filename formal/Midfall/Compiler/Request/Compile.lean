import Midfall.Compiler.Request.Format

/-! From a canonical binary request to the two emitted Solidity files.
The pinned backend uses a PUBLIC TEST EXPONENT, disclosed by the input
bytes. Use disposable public test parameters only, never private or
ceremony material. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances YulSemantics.EVM
open Solidity (Mode Context Run Exact SourceYes fresh)
open Solidity.Interface (Deployment Initialized)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Release

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {q : Pinned.Request} {bs : Bytes} {fuel budget : Nat} {a x y : Artifact} {m : Mode}
  {W : ExecEnv} {addr : U256} {f : Files} {C : Context}

def generate (fuel : Nat) (bs : Bytes) (m : Mode) : Option Artifact :=
  (decode bs).bind (fun q => Pinned.generate fuel q m)

def check (fuel : Nat) (bs : Bytes) (m : Mode) (f : Files) : Bool :=
  match decode bs with
  | some q => Pinned.check fuel q m f
  | none => false

@[simp] theorem generate_encode :
    generate fuel (encode q) m = Pinned.generate fuel q m := by
  simp [generate]

@[simp] theorem check_encode :
    check fuel (encode q) m f = Pinned.check fuel q m f := by
  simp [check]

theorem refused (h : decode bs = none) :
    generate fuel bs m = none ∧ check fuel bs m f = false := by
  simp [generate,check,h]

theorem generate_iff :
    generate fuel bs m = some a ↔ ∃ q, encode q = bs ∧ Pinned.generate fuel q m = some a := by
  simp only [generate,Option.bind_eq_some_iff,decode_iff]

theorem check_iff : check fuel bs m f = true ↔
    ∃ q, encode q = bs ∧ Pinned.check fuel q m f = true := by
  constructor
  · intro h
    unfold check at h
    split at h
    · rename_i x hx
      exact ⟨x,decode_iff.mp hx,h⟩
    · contradiction
  · rintro ⟨x,rfl,hx⟩
    rwa [check_encode]

theorem files_iff : check fuel bs m f = true ↔
    ∃ a, generate fuel bs m = some a ∧ a.files = f := by
  constructor
  · intro h
    obtain ⟨x,rfl,hx⟩ := check_iff.mp h
    obtain ⟨a,ha,hf⟩ := Release.identity.mp hx
    exact ⟨a,generate_encode.trans ha,hf⟩
  · rintro ⟨a,h,hf⟩
    obtain ⟨x,rfl,hx⟩ := generate_iff.mp h
    rw [check_encode]
    exact Release.identity.mpr ⟨a,hx,hf⟩

theorem exact_files (h : generate fuel bs m = some a) :
    check fuel bs m f = true ↔ f = a.files := by
  rw [files_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [h] at hx
    exact congrArg Artifact.files (Option.some.inj hx.symm)
  · rintro rfl
    exact ⟨a,h,rfl⟩

theorem correct (h : generate fuel bs m = some a) :
    ∃! q, encode q = bs ∧ Pinned.generate fuel q m = some a ∧
      InputOK q.input ∧ Provenance fuel q.input m a ∧ ValidFor fuel q.input m a ∧
      Solidity.PublicAPI q.input a.out a.files Backend.product Backend.gas ∧ Scope.Checked a.files := by
  obtain ⟨q,rfl,hq⟩ := generate_iff.mp h
  obtain ⟨hi,hp,hv,hs⟩ := Pinned.correct hq
  exact ⟨q,⟨rfl,hq,hi,hp,hv,hs,Release.grammar hq⟩,fun _ hu => injective hu.1⟩

/-- Joint certificate for the exact output pair, its deployment and all
calls. The same deployed context is used for every native proof. -/
structure Certified (q : Pinned.Request) (a : Artifact) (f : Files)
    (W : ExecEnv) (addr : U256) (C : Context) : Prop where
  files : a.files = f
  grammar : Scope.Checked f
  deployment : Deployment q.input a.out f Backend.product Backend.gas W addr
    (wordToBytesBE addr) a.out.out.model.buildId C
  native : ∀ π u, u.size = q.instances →
    (q.verify π u = .ok () ↔ ∃ cd, a.encode q.input π u = .ok cd ∧
      SourceYes (callsOf Backend.product) Backend.gas f.1 C cd)
  caller : ∀ cd, SourceYes (callsOf Backend.product) Backend.gas f.1 C cd ↔
    ∃ π u, u.size = q.instances ∧ a.encode q.input π u = .ok cd ∧ q.verify π u = .ok ()
  equivalent : Equivalent q.input a Backend.product Backend.gas C

theorem accepted (h : check fuel bs m f = true)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! q, encode q = bs ∧ ∃ a C, Pinned.generate fuel q m = some a ∧ Certified q a f W addr C := by
  obtain ⟨q,rfl,hq⟩ := check_iff.mp h
  obtain ⟨a,C,hc,rfl,d,e,c,eq⟩ := Pinned.accepted hq hw ha
  exact ⟨q,⟨rfl,a,C,hc,rfl,Release.grammar hc,d,e,c,eq⟩,fun _ hu => injective hu.1⟩

theorem certified_compiler (h : generate fuel bs m = some a)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! q, encode q = bs ∧ Pinned.generate fuel q m = some a ∧
      ∃ C, Certified q a a.files W addr C := by
  obtain ⟨q,rfl,hq⟩ := generate_iff.mp h
  obtain ⟨d,e⟩ := (Release.source hq).deploy (Pinned.laws q) hw ha
  exact ⟨q,⟨rfl,hq,_,rfl,Release.grammar hq,d,e.native,e.caller,e⟩,fun _ hu => injective hu.1⟩

theorem pair (hx : generate fuel bs .qvm = some x) (hy : generate budget bs .direct = some y)
    {W₁ W₂ : ExecEnv} {a₁ a₂ : U256}
    (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃! q, encode q = bs ∧ ∃ X Y,
      Certified q x x.files W₁ a₁ X ∧ Certified q y y.files W₂ a₂ Y ∧
      Agreement q.input x y Backend.product Backend.gas X Y := by
  obtain ⟨q,rfl,hq⟩ := generate_iff.mp hx
  rw [generate_encode] at hy
  obtain ⟨X,Y,dx,dy,e⟩ := Pinned.pair hq hy hw₁ hw₂ ha₁ ha₂
  exact ⟨q,⟨rfl,X,Y,⟨rfl,Release.grammar hq,dx,e.qvm.native,e.qvm.caller,e.qvm⟩,
    ⟨rfl,Release.grammar hy,dy,e.direct.native,e.direct.caller,e.direct⟩,e⟩,
    fun _ hu => injective hu.1⟩

#assert_axioms generate_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms generate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

