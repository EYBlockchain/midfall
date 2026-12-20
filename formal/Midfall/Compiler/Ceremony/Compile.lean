import Midfall.Compiler.Ceremony.Release
import Midfall.Compiler.Request.Compile

/-! Public-point compiler API for QVM and literal Direct. These are
conditional outputs. Before relying on either pair require the pairing
result on `frameOf bs`. `generate_eq` and `check_eq` identify even failures
with the original typed compiler, under only that public relation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release
open Solidity (Mode Context)
open YulSemantics.EVM (ExecEnv U256)

variable {x : Pinned.Request} {bs : Bytes} {fuel budget : Nat} {a : Artifact} {m : Mode}
  {W : ExecEnv} {addr : U256} {files : Files}

def generate (fuel : Nat) (bs : Bytes) (m : Mode) : Option Artifact :=
  (decode bs).bind fun q => q.compile fuel m

def check (fuel : Nat) (bs : Bytes) (m : Mode) (files : Files) : Bool :=
  match generate fuel bs m with
  | none => false
  | some out => decide (out.files = files)

theorem generate_eq (hτ : Attested bs) (hx : Denotes bs x) :
    generate fuel bs m = Pinned.generate fuel x m := by
  obtain ⟨q,s,hd,hs,rfl⟩ := hx
  unfold generate
  rw [hd]
  exact Input.compile_eq ((attested_iff hd).mp hτ) hs fuel m

theorem check_eq (hτ : Attested bs) (hx : Denotes bs x) :
    check fuel bs m files = Pinned.check fuel x m files := by
  unfold check
  rw [generate_eq hτ hx]
  rfl

theorem refused (h : decode bs = none) :
    generate fuel bs m = none ∧ check fuel bs m files = false := by
  simp [generate,check,h]

theorem exact_files (h : generate fuel bs m = some a) :
    check fuel bs m files = true ↔ files = a.files := by
  unfold check
  rw [h]
  exact decide_eq_true_iff.trans eq_comm

theorem correct (hτ : Attested bs) (h : generate fuel bs m = some a) :
    ∃! x, Denotes bs x ∧ Pinned.generate fuel x m = some a ∧ InputOK x.input ∧
      Provenance fuel x.input m a ∧ ValidFor fuel x.input m a ∧
      Solidity.PublicAPI x.input a.out a.files Backend.product Backend.gas ∧ Scope.Checked a.files := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [generate_eq hτ hx] at h
  obtain ⟨hi,hp,hv,hs⟩ := Pinned.correct h
  exact ⟨x,⟨hx,h,hi,hp,hv,hs,Release.grammar h⟩,fun _ hy => hu _ hy.1⟩

theorem certified_compiler (hτ : Attested bs) (h : generate fuel bs m = some a)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! x, Denotes bs x ∧ Pinned.generate fuel x m = some a ∧
      ∃ C, Request.Certified x a a.files W addr C := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [generate_eq hτ hx] at h
  obtain ⟨d,e⟩ := (Release.source h).deploy (Pinned.laws x) hw ha
  exact ⟨x,⟨hx,h,_,rfl,Release.grammar h,d,e.native,e.caller,e⟩,fun _ hy => hu _ hy.1⟩

theorem accepted (hτ : Attested bs) (h : check fuel bs m files = true)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! x, Denotes bs x ∧ ∃ a C, Pinned.generate fuel x m = some a ∧
      Request.Certified x a files W addr C := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [check_eq hτ hx] at h
  obtain ⟨a,C,hc,rfl,d,e,c,eq⟩ := Pinned.accepted h hw ha
  exact ⟨x,⟨hx,a,C,hc,rfl,Release.grammar hc,d,e,c,eq⟩,fun _ hy => hu _ hy.1⟩

#assert_axioms generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

