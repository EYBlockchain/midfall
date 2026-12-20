import Midfall.Compiler.Coverage.Flow.AccessBudgetBase

/-! The largest interpolation row has at most 2,000 points and a quadratic basis expansion. -/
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

theorem basis (a : Nat × Int) (hp : ps.length ≤ 2000) :
    count 61 (PcsCode.basis rs ps a) ≤ 2001 := by
  rw [PcsCode.basis,Budget.append,simple (d := 60) _ (by intro x; rfl)]
  change 1 + (Pcs.Render.others ps a.1).length ≤ 2001
  have hh : (Pcs.Render.others ps a.1).length ≤ (enumIdx ps).length :=
    List.length_filterMap_le ..
  rw [enumLen] at hh
  omega

theorem prefixProducts (n : Nat) :
    count 61 (PcsCode.prefixProducts n) ≤ 1 + n + n := by
  rw [PcsCode.prefixProducts,Budget.append,simple (d := 60) _ (by intro x; rfl),
    List.length_drop,enumLen,PcsText.batch_length]
  change 1 + (n+n-1) ≤ _
  omega

theorem horner (i k : Nat) (hn : n ≤ 2000) :
    count 61 (PcsCode.horner i k n) ≤ 20000 := by
  let seq := ((List.range (PcsCode.batch n).length).drop 1).reverse
  have hseq : seq.length ≤ 4000 := by
    unfold seq
    rw [List.length_reverse,List.length_drop,List.length_range,
      PcsText.batch_length]
    omega
  have hi := usingBound 61 seq (PcsCode.inverse n) hseq (n := 2) (fun _ _ => le_rfl)
  have ht := usingBound 61 (List.range n) (PcsCode.term k)
    (List.length_range.trans_le hn) (n := 2) (fun _ _ => le_rfl)
  have hd : count 61 (((List.range n).drop 1).map PcsCode.denominator) ≤ n := by
    rw [simple (d := 60) _ (by intro x; rfl),List.length_drop,List.length_range]
    omega
  simp only [PcsCode.horner,Budget.append]
  change count 61 (PcsCode.prefixProducts n) + 1 + count 61 (seq.flatMap (PcsCode.inverse n)) +
    1 + (1 + count 61 (((List.range n).drop 1).map PcsCode.denominator)) + 1 +
    count 61 ((List.range n).flatMap (PcsCode.term k)) + 1 ≤ _
  have hp := prefixProducts n
  omega

theorem perSet (rs : List Int) (i k : Nat) (hp : ps.length ≤ 2000) :
    count 61 (pcsSetBlockAst i ps rs k) ≤ 5000000 := by
  rw [PcsCode.set_eq,PcsCode.interpolateSet]
  split
  · exact show 4 ≤ 5000000 by decide
  · have hb := usingBound 61 (enumIdx ps) (PcsCode.basis rs ps)
      ((enumLen ps).trans_le hp) (n := 2001) (fun a _ => basis a hp)
    rw [Budget.append,Budget.append,←List.flatMap_def,simple (d := 60) _ (by intro x; rfl),enumLen]
    have hh := horner i k hp
    omega

#assert_axioms basis [propext, Classical.choice, Quot.sound] native []
#assert_axioms prefixProducts [propext, Classical.choice, Quot.sound] native []
#assert_axioms horner [propext, Classical.choice, Quot.sound] native []
#assert_axioms perSet [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
