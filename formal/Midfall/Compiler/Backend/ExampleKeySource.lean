import Midfall.Compiler.Backend.ExampleFront
import Midfall.Compiler.Backend.KeySections

/-!
The generated keys in both modes pass the original source checker and
the independent lexical and scope checks for the final release.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance keyRunModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance keyRunModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

open Lean Meta Elab Tactic in
private theorem keyProjection :
    (qEval.val.toOption.map fun q => q.out.plan.vk) =
      (dEval.val.toOption.map fun d => d.result.out.plan.vk) := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

theorem same_key {q : CertOut} {d : Direct.Product} (hq : Generates input q)
    (hd : Direct.generate input = .ok d) : q.out.plan.vk = d.result.out.plan.vk := by
  have h := keyProjection
  unfold Generates at hq
  rw [← qEval.property,← dEval.property,hq,hd] at h
  exact Option.some.inj h

private noncomputable def keyRegion : Bool :=
  match qEval.val with
  | .ok q =>
      let vk := q.out.plan.vk
      let ast := Source.Key.ast vk
      Lex.region.val [] [] ast ast && decide (vk.runtimeLen ≤ 24576)
  | _ => false

private theorem keyRegion_true : keyRegion = true := by decide +kernel

private noncomputable def keyText : Bool :=
  match qEval.val with
  | .ok q =>
      let vk := q.out.plan.vk
      let chars := Lex.keyRest vk
      let ast := Source.Key.ast vk
      Lex.Local.verified chars (Lex.keyClose ast)
  | _ => false

private theorem keyText_true : keyText = true := by decide +kernel

theorem qKey_checked {q : CertOut} (hq : Generates input q) :
    Source.Key.check (sources q).2 q.out.plan.vk = true ∧
      Scope.keyCheck (sources q).2 = true := by
  have hs := keyRegion_true
  have ht := keyText_true
  unfold Generates at hq
  unfold keyRegion at hs
  unfold keyText at ht
  rw [← qEval.property,hq] at hs ht
  change (Lex.region.val [] [] (Source.Key.ast q.out.plan.vk) (Source.Key.ast q.out.plan.vk) &&
      decide (q.out.plan.vk.runtimeLen ≤ 24576)) = true at hs
  rw [Bool.and_eq_true,decide_eq_true_eq] at hs
  have pair := Lex.key_scope (vk := q.out.plan.vk) hs.1 ht
  exact ⟨Lex.key_checked (lt_of_le_of_lt hs.2 (by decide)) pair.1,pair.2⟩

theorem qKey_ok {q : CertOut} (hq : Generates input q) :
    Source.Key.check (sources q).2 q.out.plan.vk = true := (qKey_checked hq).1

theorem dKey_checked {d : Direct.Product} (hd : Direct.generate input = .ok d) :
    Source.Key.check (sources d.result).2 d.result.out.plan.vk = true ∧
      Scope.keyCheck (sources d.result).2 = true := by
  obtain ⟨q,hq⟩ := generated.1
  change Source.Key.check (renderHalo2VerifyingKey d.result.out.plan.vk).toUTF8 _ = true ∧
    Scope.keyCheck (renderHalo2VerifyingKey d.result.out.plan.vk).toUTF8 = true
  rw [← same_key hq hd]
  exact qKey_checked hq

theorem dKey_ok {d : Direct.Product} (hd : Direct.generate input = .ok d) :
    Source.Key.check (sources d.result).2 d.result.out.plan.vk = true := (dKey_checked hd).1

#assert_axioms qKey_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms dKey_checked [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
