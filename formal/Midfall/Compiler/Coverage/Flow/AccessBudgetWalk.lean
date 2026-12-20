import Midfall.Compiler.Coverage.Flow.AccessBudgetBase

/-! Each step of a signed rotation walk contributes an update and at most one store. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Coverage.Syntax.Budget (count)

namespace PcsBudget

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {α β : Type} {d n i j k p q : Nat} {xs : List α} {ys : List β}
    {m : ConstraintSystemMeta} {dat : Data} {w : VerifierMemoryLayout}
    {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {l : Vm.Plan} {rs ps : List Int} {es : List CommitmentEntry} {c : CommitmentEntry}

def putRot (rs : List Int) (x : Int) : Body :=
  ((rs.findIdx? fun r => r == x).map fun i =>
    mstoreAdd "ROT_POINTS_MPTR" (i * Generator.wordBytes) (yvar "x_pow_of_omega")).toList

theorem put (rs : List Int) (x : Int) : count 62 (putRot rs x) ≤ 1 := by
  unfold putRot
  cases rs.findIdx? fun r => r == x with
  | none => exact Nat.zero_le _
  | some i => exact Nat.le_refl 1

theorem steps (s : String) (rs : List Int) :
    count 62 (ps.flatMap (fun x => [walkStep s] ++ putRot rs x)) ≤ ps.length * 2 := by
  apply flatBound
  intro x _
  rw [Budget.append]
  change 1 + count 62 (putRot rs x) ≤ 2
  exact Nat.add_le_add_left (put rs x) 1

theorem backwards (rs : List Int) (lo : Int) (hl : PcsProof.Small lo) :
    count 62 (if lo < 0 then [yset "x_pow_of_omega" (yvar "x")] ++
      (intRange lo 0).reverse.flatMap (fun x => [walkStep "omega_inv"] ++ putRot rs x)
      else []) ≤ 1 + 2^31 * 2 := by
  split
  · rw [Budget.append]
    refine Nat.add_le_add (Nat.le_refl 1) ((steps _ _).trans ?_)
    rw [PcsProof.negative,List.length_map,List.length_range]
    unfold PcsProof.Small at hl
    omega
  · exact Nat.zero_le _

theorem combined (rs : List Int) (ps : List (List Int)) (lo hi : Int) (hl : PcsProof.Small lo)
    (hu : PcsProof.Small hi) : count 62 (pcsBlock1Ast rs hi lo false ps) ≤ 2^34 := by
  simp only [pcsBlock1Ast,Bool.false_eq_true,ite_false,List.append_nil,Budget.append]
  have hw := (steps (ps := intRangeInclusive 1 hi) "omega" rs)
  have he : (intRangeInclusive 1 hi).length ≤ 32767 := by
    rw [PcsProof.positive,List.length_map,List.length_range]
    unfold PcsProof.Small at hu
    omega
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 4) (put rs 0))
    (hw.trans (Nat.mul_le_mul_right 2 he))) (backwards rs lo hl)).trans (show 4 + 1 + 32767*2 + (1+2^31*2) ≤ 2^34 by decide)

theorem walk (hw : ∀ x ∈ Pcs.Render.rotations z, PcsProof.Small x) :
    count 62 (PcsCode.walk z) ≤ 2^34 :=
  combined _ _ _ _ (PcsProof.min_small hw) (PcsProof.max_small hw)

theorem powers (n : Nat) (tr : Bool) : count 62 (pcsBlock2Ast n tr) ≤ 10 := by
  unfold pcsBlock2Ast
  split
  · exact Nat.le_refl 10
  · exact show 2 ≤ 10 by decide

#assert_axioms put [propext, Classical.choice, Quot.sound] native []
#assert_axioms steps [propext, Classical.choice, Quot.sound] native []
#assert_axioms backwards [propext, Classical.choice, Quot.sound] native []
#assert_axioms combined [propext, Classical.choice, Quot.sound] native []
#assert_axioms walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms powers [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
