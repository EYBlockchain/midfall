import Midfall.Compiler.Ceremony.Validate

/-! Compose the decidable checks with QVM or Direct generation. On the
public pairing domain these produce exactly the same intermediates as the
typed compiler, with no requirement that generation succeed. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul (blsR)
open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

namespace Input

variable {q : Input} {s : G2fold}

def runVM (q : Input) (fuel : Nat) : Option CertOut :=
  q.vm.toOption.filter fun o => q.checkVM fuel o && Vm.validate q.key o.out.plan

private theorem toOption_ok {α : Type} {v : Except Fault α} {o : α} :
    v.toOption = some o ↔ v = .ok o := by
  cases v <;> simp [Except.toOption]

theorem runVM_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) :
    q.runVM fuel = Vm.compile fuel (q.model s) := by
  apply Option.ext
  intro o
  refine Iff.trans ?_ (Vm.compile_iff fuel (q.model s) o).symm
  rw [runVM,Option.filter_eq_some_iff,toOption_ok,vm_eq hτ hs,Bool.and_eq_true,
    checkVM_iff hτ hs,Vm.validate_iff]
  refine Iff.trans and_assoc.symm (and_congr ?_ Iff.rfl)
  exact (compileVm_iff fuel (q.model s) o).symm

def runDirect (q : Input) (typed : Bool := false) : Option Direct.Product := do
  let o ← (q.direct typed).toOption
  if q.checkDirect o then some o else none

theorem runDirect_eq (hτ : q.Attested) (hs : q.Represents s) (typed : Bool := false) :
    q.runDirect typed = Direct.compile (q.model s) typed := by
  unfold runDirect
  simp only [direct_eq hτ hs typed,checkDirect_eq hs]
  rfl

def build (q : Input) (fuel : Nat) : Solidity.Mode → Option Solidity.Artifact
  | .qvm => (q.runVM fuel).map Solidity.Artifact.qvm
  | .direct => do
    let o ← q.runDirect
    let fs ← Direct.parse o.build
    return .direct o fs

theorem build_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.build fuel m = Solidity.build fuel (q.model s) m := by
  cases m
  · rw [build,runVM_eq hτ hs]
    rfl
  · rw [build,runDirect_eq hτ hs]
    rfl

def source (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Solidity.Artifact := do
  let a ← q.build fuel m
  if decide (Solidity.consistent q.context a) && Source.check a.output (Solidity.target q.context a)
  then some a else none

theorem source_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.source fuel m = Solidity.compile fuel (q.model s) m := by
  unfold source
  rw [build_eq hτ hs]
  rfl

end Input

#assert_axioms Input.runVM_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.runDirect_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.build_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.source_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

