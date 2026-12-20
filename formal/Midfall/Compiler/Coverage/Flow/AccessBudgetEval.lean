import Midfall.Compiler.Coverage.Flow.AccessBudgetBase

/-! Bound the statement count of either strategy for each commitment group. -/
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

theorem staged (a : Nat × CommitmentEntry) :
    count 62 (PcsCode.stage p n a) = a.2.evals.length := by
  rw [PcsCode.stage,simple (d := 61) _ (by intro x; rfl),enumLen]

theorem straight (a : Nat × CommitmentEntry) :
    count 62 (PcsCode.straight a) = a.2.evals.length := by
  rw [PcsCode.straight,simple (d := 61) _ (by intro x; rfl),enumLen]

theorem rolled (p n k : Nat) :
    count 62 (PcsCode.rolled p n k) = n + 8 := by
  rw [PcsCode.rolled,Budget.cons,Budget.cons,Budget.singleton]
  change 1 + 0 + (1 + 0 + (1 + (1 + 1 + count 61 (PcsCode.rollBody n)))) = _
  rw [PcsCode.rollBody,Budget.append,Budget.append,simple (d := 60) _ (by intro x; rfl),
    List.length_range]
  change 1 + 0 + (1 + 0 + (1 + (1 + 1 + (1 + n + 2)))) = _
  omega

theorem block3 (hh : PcsCode.Shape p i c es) :
    count 62 (PcsCode.block3 p i c es) ≤ 5000000 := by
  have hn := hh.size
  have he : (enumIdx (c::es)).length ≤ 2000 := by rw [enumLen]; exact hh.count
  have hw (a : Nat × CommitmentEntry) (ha : a ∈ enumIdx (c::es)) :
      a.2.evals.length ≤ 2000 := (hh.width _ (enumMem ha)).trans_le hn
  have hs : count 62 ((enumIdx c.evals).map PcsCode.seed) = c.evals.length := by
    rw [simple (d := 61) _ (by intro x; rfl),enumLen]
  have ht : count 62 ((List.range c.evals.length).map (PcsCode.persist i)) =
      c.evals.length := by rw [simple (d := 61) _ (by intro x; rfl),List.length_range]
  rw [PcsCode.block3]
  split
  · have hstage := usingBound 62 _ (PcsCode.stage p c.evals.length) he (n := 2000)
      (fun a ha => (staged a).trans_le (hw a ha))
    rw [Budget.append,Budget.append,Budget.append,hs,ht,rolled]
    omega
  · have hd : ((enumIdx (c::es)).drop 1).length ≤ 2000 := by rw [List.length_drop]; omega
    have hu := usingBound 62 _ PcsCode.straight hd (n := 2000)
      (fun a ha => (straight a).trans_le (hw a (List.mem_of_mem_drop ha)))
    rw [Budget.append,Budget.append,hs,ht]
    omega

theorem slot (h : PcsText.Ready m dat w z bs)
    {b : Body} (hb : b ∈ PcsText.slots z w.pcsQEvalSourceTableMptr bs) :
    count 62 b ≤ 5000000 := by
  obtain ⟨⟨j,es⟩,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨c,cs,rfl,hc⟩ := PcsCode.shape h hj
  dsimp only
  rw [PcsCode.block3_eq]
  exact block3 hc

#assert_axioms staged [propext, Classical.choice, Quot.sound] native []
#assert_axioms straight [propext, Classical.choice, Quot.sound] native []
#assert_axioms rolled [propext, Classical.choice, Quot.sound] native []
#assert_axioms block3 [propext, Classical.choice, Quot.sound] native []
#assert_axioms slot [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
