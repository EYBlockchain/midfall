import Midfall.Compiler.Coverage.Vm.WideSide

/-! A logarithmic kernel computation for the two challenge checks. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

def square (x : Fr r) : Nat → Fr r
  | 0 => x
  | k+1 => let y := square x k; y * y

theorem square_eq (x : Fr r) (k : Nat) : square x k = x ^ (2 ^ k) := by
  induction k with
  | zero => simp [square]
  | succ k ih => rw [square,ih,pow_succ,pow_mul,pow_two]

def tests (k : Nat) : Except Fault (Fr r) → Bool
  | .error _ => false
  | .ok x => decide (square x k ≠ 1) && decide (x ≠ 0)

theorem regular {E : Tune} {vk : Key} {inst : Array (Fr r)} {π : Bytes} {k : Nat}
    (hn : vk.domain.n = 2 ^ k)
    (ht : tests k (readPoint E vk inst (Transcript.initFromBytes π)) = true) :
    Regular E vk inst π := by
  cases h : readPoint E vk inst (Transcript.initFromBytes π) with
  | error _ => rw [h] at ht; contradiction
  | ok x =>
    rw [h,tests,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,square_eq] at ht
    exact ⟨x,h,hn.symm ▸ ht.1,ht.2⟩

#assert_axioms square_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms regular [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
