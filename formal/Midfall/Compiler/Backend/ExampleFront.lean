import Midfall.Compiler.Backend.ExampleConstants

/-!
Both concrete outputs pass every static check before the source linker.
The QVM still needs the legacy whole-program scans. These reductions
expose precisely the two remaining source obligations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance frontModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance frontModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


variable {q : CertOut} {d : Direct.Product} {fs : Source.Body}

theorem consistent_outputs (hq : Generates input q) (hd : Direct.generate input = .ok d) :
    Solidity.consistent input (.qvm q) ∧
    ∀ code, Solidity.consistent input (.direct d code) := by
  obtain ⟨qk,dk,_⟩ := parse_ok hq hd
  obtain ⟨qw,dw⟩ := works hq hd
  simp only [wireCheckFor, Bool.and_eq_true] at qw dw
  exact ⟨⟨qConfig hq,qk,qw.1.2⟩, fun _ => ⟨dConfig hd,dk,dw.1.2⟩⟩

private theorem source_iff (fuel : Nat) (m : Mode) (a : Solidity.Artifact)
    (h : Solidity.consistent input a) :
    Solidity.compile fuel input m = some a ↔
      Solidity.build fuel input m = some a ∧ Source.check a.output (target input a) = true := by
  constructor
  · intro hs
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hs
    split at he
    · rename_i eq
      cases he
      exact ⟨hb,(Bool.and_eq_true_iff.mp eq).2⟩
    · contradiction
  · rintro ⟨hb,hc⟩
    simp only [Solidity.compile,hb,Option.bind_eq_bind,Option.bind_some,hc,h,decide_true,
      Bool.and_true,ite_true]

theorem direct_iff (fuel : Nat)
    (hd : Direct.generate input = .ok d) (hf : Direct.parse d.build = some fs) :
    Solidity.compile fuel input .direct = some (.direct d fs) ↔
      Source.check d.result (target input (.direct d fs)) = true := by
  obtain ⟨_,hq⟩ := generated.1
  have hc := (checked_outputs hq hd).direct
  have hb : Solidity.build fuel input .direct = some (.direct d fs) := by
    simp only [Solidity.build,hc,hf,Option.bind_eq_bind,Option.bind_some]
    rfl
  exact (source_iff fuel .direct _ ((consistent_outputs hq hd).2 fs)).trans
    (and_iff_right hb)

theorem qvm_iff (fuel : Nat) (hq : Generates input q) :
    Solidity.compile fuel input .qvm = some (.qvm q) ↔
      programChecks fuel (renderOf input q) = true ∧
      Source.check q (target input (.qvm q)) = true := by
  obtain ⟨_,hd⟩ := generated.2
  refine (source_iff fuel .qvm _ (consistent_outputs hq hd).1).trans (and_congr ?_ Iff.rfl)
  refine Iff.trans ?_ (vm_iff fuel hq (checked_outputs hq hd))
  simp only [Solidity.build,Option.map_eq_some_iff,Solidity.Artifact.qvm.injEq,
    exists_eq_right, Bool.false_eq_true, ↓reduceIte]

#assert_axioms consistent_outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms qvm_iff [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
