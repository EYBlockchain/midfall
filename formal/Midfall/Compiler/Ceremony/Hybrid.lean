import Midfall.Compiler.Ceremony.Optimize

/-! The same public setup attestation covers both Direct lowerings and
the QVM. In particular the optimized verifier agrees with QVM on all
calldata in the certified source semantics. -/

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

variable {opts : Optimized.Options}

def generateOptimized (fuel : Nat) (bs : Bytes) (opts : Optimized.Options := {}) :
    Option Artifact :=
  (decode bs).bind fun q => q.optimized fuel opts

def checkOptimized (fuel : Nat) (bs : Bytes) (opts : Optimized.Options) (files : Files) : Bool :=
  match generateOptimized fuel bs opts with
  | none => false
  | some out => decide (out.files = files)

theorem generateOptimized_eq (hτ : Attested bs) (hx : Denotes bs x) :
    generateOptimized fuel bs opts = Optimized.compile fuel x.input opts := by
  obtain ⟨q,s,hd,hs,rfl⟩ := hx
  unfold generateOptimized
  rw [hd]
  exact Input.optimized_eq ((attested_iff hd).mp hτ) hs fuel opts

theorem checkOptimized_eq (hτ : Attested bs) (hx : Denotes bs x) :
    checkOptimized fuel bs opts files = Optimized.checkFiles fuel x.input opts files := by
  unfold checkOptimized
  rw [generateOptimized_eq hτ hx]
  rfl

theorem optimized_exact_files (h : generateOptimized fuel bs opts = some a) :
    checkOptimized fuel bs opts files = true ↔ files = a.files := by
  unfold checkOptimized
  rw [h]
  exact decide_eq_true_iff.trans eq_comm

theorem optimized_certified (hτ : Attested bs) (h : generateOptimized fuel bs opts = some a)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! x, Denotes bs x ∧ Optimized.compile fuel x.input opts = some a ∧
      ∃ C, Request.Certified x a a.files W addr C := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [generateOptimized_eq hτ hx] at h
  obtain ⟨d,e⟩ := Optimized.deploy h (Pinned.laws x) hw ha
  exact ⟨x,⟨hx,h,_,rfl,Optimized.scope_ok h,d,e.native,e.caller,e⟩,fun _ hy => hu _ hy.1⟩

theorem checked_optimized (hτ : Attested bs) (h : checkOptimized fuel bs opts files = true)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! x, Denotes bs x ∧ ∃ a C, Optimized.compile fuel x.input opts = some a ∧
      Request.Certified x a files W addr C := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [checkOptimized_eq hτ hx] at h
  obtain ⟨a,hc,rfl⟩ := Optimized.checkFiles_iff.mp h
  obtain ⟨d,e⟩ := Optimized.deploy hc (Pinned.laws x) hw ha
  exact ⟨x,⟨hx,a,_,hc,rfl,Optimized.scope_ok hc,d,e.native,e.caller,e⟩,fun _ hy => hu _ hy.1⟩

variable {v d : Artifact} {W₁ W₂ : ExecEnv} {a₁ a₂ : U256}

theorem pair (hτ : Attested bs) (hv : generate fuel bs .qvm = some v)
    (hd : generate budget bs .direct = some d)
    (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃! x, Denotes bs x ∧ ∃ X Y,
      Request.Certified x v v.files W₁ a₁ X ∧ Request.Certified x d d.files W₂ a₂ Y ∧
      Agreement x.input v d Backend.product Backend.gas X Y := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [generate_eq hτ hx] at hv hd
  obtain ⟨X,Y,dv,dd,e⟩ := Pinned.pair hv hd hw₁ hw₂ ha₁ ha₂
  exact ⟨x,⟨hx,X,Y,⟨rfl,Release.grammar hv,dv,e.qvm.native,e.qvm.caller,e.qvm⟩,
    ⟨rfl,Release.grammar hd,dd,e.direct.native,e.direct.caller,e.direct⟩,e⟩,
    fun _ hy => hu _ hy.1⟩

theorem optimized_pair (hτ : Attested bs) (hv : generate fuel bs .qvm = some v)
    (hd : generateOptimized budget bs opts = some d)
    (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃! x, Denotes bs x ∧ ∃ X Y,
      Request.Certified x v v.files W₁ a₁ X ∧ Request.Certified x d d.files W₂ a₂ Y ∧
      Agreement x.input v d Backend.product Backend.gas X Y := by
  obtain ⟨x,hx,hu⟩ := unique hτ
  rw [generate_eq hτ hx] at hv
  rw [generateOptimized_eq hτ hx] at hd
  have laws := Pinned.laws x
  obtain ⟨dv,ev⟩ := (Release.source hv).deploy laws hw₁ ha₁
  obtain ⟨dd,ed⟩ := Optimized.deploy hd laws hw₂ ha₂
  have e := Optimized.agreement hv hd laws dv.value dv.key dd.value dd.key
  exact ⟨x,⟨hx,_,_,⟨rfl,Release.grammar hv,dv,ev.native,ev.caller,ev⟩,
    ⟨rfl,Optimized.scope_ok hd,dd,ed.native,ed.caller,ed⟩,e⟩,fun _ hy => hu _ hy.1⟩

#assert_axioms generateOptimized_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkOptimized_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

