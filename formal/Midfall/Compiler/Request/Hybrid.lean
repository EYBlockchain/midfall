import Midfall.Compiler.Request.Compile
import Midfall.Compiler.Optimized.Public

/-! The same canonical public-test input drives the optional hybrid
Direct optimizer. The public G2 test exponent is disclosed. Never use
private or ceremony material. -/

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

variable {opts : Optimized.Options}

def generateOptimized (fuel : Nat) (bs : Bytes) (opts : Optimized.Options := {}) :
    Option Artifact :=
  (decode bs).bind (fun q => Optimized.compile fuel q.input opts)

def checkOptimized (fuel : Nat) (bs : Bytes) (opts : Optimized.Options) (f : Files) : Bool :=
  match generateOptimized fuel bs opts with
  | some a => decide (a.files = f)
  | none => false

@[simp] theorem optimized_encode :
    generateOptimized fuel (encode q) opts = Optimized.compile fuel q.input opts := by
  simp [generateOptimized]

theorem optimized_iff :
    generateOptimized fuel bs opts = some a ↔
      ∃ q, encode q = bs ∧ Optimized.compile fuel q.input opts = some a := by
  simp only [generateOptimized,Option.bind_eq_some_iff,decode_iff]

theorem optimized_files :
    checkOptimized fuel bs opts f = true ↔
      ∃ a, generateOptimized fuel bs opts = some a ∧ a.files = f := by
  unfold checkOptimized
  cases h : generateOptimized fuel bs opts <;> simp

theorem optimized_exact_files (h : generateOptimized fuel bs opts = some a) :
    checkOptimized fuel bs opts f = true ↔ f = a.files := by
  unfold checkOptimized
  rw [h]
  exact decide_eq_true_iff.trans eq_comm

theorem optimized_certified (h : generateOptimized fuel bs opts = some a)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! q, encode q = bs ∧ Optimized.compile fuel q.input opts = some a ∧
      ∃ C, Certified q a a.files W addr C := by
  obtain ⟨q,rfl,hq⟩ := optimized_iff.mp h
  obtain ⟨d,e⟩ := Optimized.deploy hq (Pinned.laws q) hw ha
  exact ⟨q,⟨rfl,hq,_,rfl,Optimized.scope_ok hq,d,e.native,e.caller,e⟩,fun _ hu => injective hu.1⟩

theorem checked_optimized (h : checkOptimized fuel bs opts f = true)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃! q, encode q = bs ∧ ∃ a C, Optimized.compile fuel q.input opts = some a ∧
      Certified q a f W addr C := by
  obtain ⟨a,hc,rfl⟩ := optimized_files.mp h
  obtain ⟨q,⟨he,hq,C,d⟩,_⟩ := optimized_certified hc hw ha
  exact ⟨q,⟨he,a,C,hq,d⟩,fun _ hu => injective (hu.1.trans he.symm)⟩

theorem optimized_pair (hx : generate fuel bs .qvm = some x)
    (hy : generateOptimized budget bs opts = some y)
    {W₁ W₂ : ExecEnv} {a₁ a₂ : U256}
    (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃! q, encode q = bs ∧ ∃ X Y,
      Certified q x x.files W₁ a₁ X ∧ Certified q y y.files W₂ a₂ Y ∧
      Agreement q.input x y Backend.product Backend.gas X Y := by
  obtain ⟨q,rfl,hq⟩ := generate_iff.mp hx
  rw [optimized_encode] at hy
  have laws := Pinned.laws q
  obtain ⟨dx,ex⟩ := (Release.source hq).deploy laws hw₁ ha₁
  obtain ⟨dy,ey⟩ := Optimized.deploy hy laws hw₂ ha₂
  have e := Optimized.agreement hq hy laws dx.value dx.key dy.value dy.key
  exact ⟨q,⟨rfl,_,_,⟨rfl,Release.grammar hq,dx,ex.native,ex.caller,ex⟩,
    ⟨rfl,Optimized.scope_ok hy,dy,ey.native,ey.caller,ey⟩,e⟩,fun _ hu => injective hu.1⟩

#assert_axioms optimized_encode [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

