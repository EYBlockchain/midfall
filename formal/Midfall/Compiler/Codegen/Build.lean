import Midfall.Compiler.Permissions.Certificate
import Midfall.Compiler.Optimized.Public
import Midfall.Compiler.Scope.Certificate

/-! Uniform API for QVM, structured Direct, and optimized Direct. -/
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



/-- Optimizations affect the implementation of Direct. They cannot
change the serialized proof, statement, public inputs or quotient mode. -/
inductive Target where
  | qvm
  | direct
  | optimized (options : Optimized.Options := {})
  deriving DecidableEq, Repr

def Target.mode : Target → Mode
  | .qvm => .qvm
  | .direct | .optimized _ => .direct

def generate (budget : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Target → Option Artifact
  | .qvm => Release.compile budget gi .qvm
  | .direct => Release.compile budget gi .direct
  | .optimized opts => Optimized.compile budget gi opts

/-- Only this pair of files is delivered to the Solidity compiler. -/
def emit (budget : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target) : Option Files :=
  (generate budget gi target).map (·.files)

/-- Recompute both files on the requested input and compare every byte.
Recompute after changing any input, budget, template, model or option. -/
def check (budget : Nat) (gi : GenInput r G₁ G₂ Gₜ) (target : Target) (pair : Files) : Bool :=
  decide (emit budget gi target = some pair)

variable {target : Target}

theorem check_iff : check fuel gi target files = true ↔
    ∃ a, generate fuel gi target = some a ∧ a.files = files := by
  simp only [check,decide_eq_true_eq,emit,Option.map_eq_some_iff]

theorem files_iff (h : generate fuel gi target = some a) :
    check fuel gi target files = true ↔ files = a.files := by
  simp [check,emit,h,eq_comm]

theorem refusal (h : generate fuel gi target = none) : check fuel gi target files = false := by
  simp [check,emit,h]

theorem canonical (h : generate fuel gi target = some a) :
    ∃ ref, Release.compile fuel gi target.mode = some ref ∧ ref.bundle = a.bundle := by
  cases target with
  | qvm | direct => exact ⟨a,h,rfl⟩
  | optimized _ => exact Optimized.base h

/-- Evidence for the exact optimization run is required in addition
to the certificate for its input plan. -/
def Produced (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Target → Prop
  | .qvm => Release.Provenance fuel gi .qvm a
  | .direct => Release.Provenance fuel gi .direct a
  | .optimized opts => ∃ d fs gen, Optimized.Verified fuel gi opts a d fs gen

theorem produced (h : generate fuel gi target = some a) : Produced fuel gi a target := by
  cases target with
  | qvm => exact Release.provenance (m := .qvm) h
  | direct => exact Release.provenance (m := .direct) h
  | optimized _ => exact Optimized.compile_sound h

theorem typed (h : generate fuel gi target = some a) :
    Release.InputOK gi ∧ a.bundle.base.mode = target.mode ∧
    Solidity.callLayout gi = some a.out.out.plan.proofLayout := by
  obtain ⟨ref,he,hb⟩ := canonical h
  refine ⟨Release.input he,?_,?_⟩
  · rw [←hb]; exact (Release.provenance he).mode
  · rw [Artifact.out,←hb]; exact Release.layout he

theorem memory (h : generate fuel gi target = some a) :
    Permissions.MemorySafe a.out.out.plan.vk.runtimeBytes a.files.1 := by
  cases target with
  | qvm => exact Permissions.canonical (m := .qvm) h
  | direct => exact Permissions.canonical (m := .direct) h
  | optimized _ => exact Permissions.optimized h

theorem scope (h : generate fuel gi target = some a) : Scope.Checked a.files := by
  cases target with
  | qvm => exact Release.grammar (m := .qvm) h
  | direct => exact Release.grammar (m := .direct) h
  | optimized _ => exact Optimized.scope_ok h

theorem named (h : generate fuel gi target = some a) (laws : BackendLaws gi product gas) :
    Scope.SourceAPI gi a.out a.files product gas := by
  apply (scope h).sourceAPI
  cases target with
  | qvm => exact (Release.source (m := .qvm) h).api laws
  | direct => exact (Release.source (m := .direct) h).api laws
  | optimized _ => exact Optimized.publicAPI h laws

theorem equivalent (h : generate fuel gi target = some a) (laws : BackendLaws gi product gas)
    (h0 : C.world.callvalue = 0) (hk : C.Matches a.out) : Release.Equivalent gi a product gas C := by
  obtain ⟨ref,he,hb⟩ := canonical h
  exact Release.equivalent_of_api he hb laws (named h laws).lowered h0 hk


#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms refusal [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms produced [propext, Classical.choice, Quot.sound] native []
#assert_axioms typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms named [propext, Classical.choice, Quot.sound] native []
#assert_axioms equivalent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
