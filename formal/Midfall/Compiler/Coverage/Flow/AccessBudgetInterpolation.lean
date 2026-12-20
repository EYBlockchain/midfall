import Midfall.Compiler.Coverage.Flow.AccessBudgetSet

/-! Count all interpolation rows in reverse order, including the scope for each row. -/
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

theorem interpolation (h : Pcs.Indexed 2000 z) :
    count 62 (PcsCode.interpolation z) ≤ 11000000000 := by
  let emit := fun i =>
    [yblock (pcsSetBlockAst i (z.pointSets.getD i []) (Pcs.Render.rotations z) (PcsText.offset z i))]
  have hl : (List.range z.pointSets.length).reverse.length ≤ 2000 := by
    rw [List.length_reverse,List.length_range]
    exact h.width
  have he : count 62 ((List.range z.pointSets.length).reverse.flatMap emit) ≤ 2000*5000001 := by
    apply usingBound _ _ _ hl
    intro i hi
    have hu := List.mem_range.mp (List.mem_reverse.mp hi)
    have hp := (h.rows _ (PcsText.getD_mem [] hu)).2
    exact Nat.add_le_add (Nat.le_refl 1) (perSet _ _ _ hp)
  rw [PcsCode.interpolation,pcsBlock4Ast,Budget.append,Budget.append,Budget.append,
    simple (d := 61) _ (by intro x; rfl),enumLen]
  change 4 + (Pcs.Render.rotations z).length +
    count 62 ((List.range z.pointSets.length).reverse.flatMap emit) + 1 ≤ _
  have hr := PcsText.rotations_le h
  omega

#assert_axioms interpolation [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
