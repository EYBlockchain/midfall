import Midfall.Compiler.Coverage.Flow.AccessBudgetBase

/-! Each linearization expansion stages at most 136 quotients and 136 fixed selectors. -/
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

open PcsCode (Cursor Pass)

theorem folded (f : Cursor → α → Cursor) (a : Cursor)
    (hf : ∀ a x, x ∈ xs → count 62 (f a x).2 ≤ count 62 a.2 + n) :
    count 62 (xs.foldl f a).2 ≤ count 62 a.2 + xs.length * n := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    have ht := ih (f a x) (fun u y hy => hf u y (List.mem_cons_of_mem _ hy))
    have hh := hf a x List.mem_cons_self
    omega

theorem limb (m : ConstraintSystemMeta) (p : Pass) (s : String) (a : Cursor) (i : Nat) :
    count 62 (PcsCode.limb m p s a i).2 ≤ count 62 a.2 + 3 := by
  rw [PcsCode.limb]
  split
  · simp only [Budget.append]
    exact (Nat.add_assoc (count 62 a.2) 2 1).le
  · simp only [Budget.append]
    exact Nat.add_le_add_left (show 2 ≤ 3 by decide) _

theorem selected (dat : Data) (p : Pass) (s : String) (a : Cursor) (i : Nat × Nat) :
    count 62 (PcsCode.selected dat p s a i).2 ≤ count 62 a.2 + 2 := by
  simp only [PcsCode.selected,PcsCode.selector,Budget.append]
  exact Nat.le_refl _

theorem expansion (h : PcsText.Inputs m dat w) (p : Pass) (k : Nat) (q cur : String) :
    count 62 (PcsCode.expansion m dat p k q cur).2 ≤ 680 := by
  obtain ⟨hl,hs⟩ := h.limbs
  let a := (List.range m.numQuotients).foldl (PcsCode.limb m p cur) (k,[])
  have ha := folded (PcsCode.limb m p cur) (k,[]) (xs := List.range m.numQuotients)
    (n := 3) (fun st x _ => limb _ _ _ st x)
  have hb := folded (PcsCode.selected dat p q) (a.1,[]) (xs := enumIdx m.simpleSelectorCols)
    (n := 2) (fun st x _ => selected _ _ _ st x)
  rw [List.length_range] at ha
  rw [enumLen] at hb
  change count 62 a.2 ≤ 0 + _ at ha
  change count 62 _ ≤ 0 + _ at hb
  simp only [PcsCode.expansion,Budget.append]
  exact (Nat.add_le_add ha hb).trans (by omega)

theorem step (h : PcsText.Inputs m dat w) (p : Pass) (j : Nat)
    (a : Cursor) (x : Nat × CommitmentEntry) :
    count 62 (PcsCode.step m dat p j a x).2 ≤ count 62 a.2 + 682 := by
  rw [PcsCode.step]
  split
  · exact Nat.le_add_right _ _
  dsimp only
  split
  · simp only [Budget.append]
    refine (Nat.add_le_add (Nat.le_refl (count 62 a.2 + 2)) (expansion h p _ _ _)).trans ?_
    omega
  · simp only [Budget.append]
    exact Nat.add_le_add_left (show 2 ≤ 682 by decide) _

#assert_axioms folded [propext, Classical.choice, Quot.sound] native []
#assert_axioms limb [propext, Classical.choice, Quot.sound] native []
#assert_axioms selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms expansion [propext, Classical.choice, Quot.sound] native []
#assert_axioms step [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
