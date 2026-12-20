import Midfall.Compiler.Backend.Capture

/-!
Concrete outputs as data. The previous existence proofs rule out
the error branch. The expressions in the successful branches retain
the original generated values.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance outputsModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance outputsModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


def chooseSuccess {ε α : Type} (x : Except ε α) (h : ∃ a, x = .ok a) :
    {a : α // x = .ok a} :=
  match x with
  | .ok a => ⟨a,rfl⟩
  | .error _ => False.elim (by obtain ⟨_,h⟩ := h; contradiction)

def qOutput : CertOut :=
  (chooseSuccess qEval.val (by rw [← qEval.property]; exact generated.1)).val

def dOutput : Direct.Product :=
  (chooseSuccess dEval.val (by rw [← dEval.property]; exact generated.2)).val

theorem qOutput_gen : Generates input qOutput :=
  qEval.property.trans (chooseSuccess qEval.val
    (by rw [← qEval.property]; exact generated.1)).property

theorem dOutput_gen : Direct.generate input = .ok dOutput :=
  dEval.property.trans (chooseSuccess dEval.val
    (by rw [← dEval.property]; exact generated.2)).property

#assert_axioms qOutput_gen [propext, Classical.choice, Quot.sound] native []
#assert_axioms dOutput_gen [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
