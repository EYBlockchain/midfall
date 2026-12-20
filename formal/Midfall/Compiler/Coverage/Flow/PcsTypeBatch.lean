import Midfall.Compiler.Coverage.Flow.PcsTypeBasis

/-! Prefix products enumerate exactly the two disjoint lists of denominators. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

open Pcs.Render (rotations)
variable {m a : Nat} {ps : List Int} {rot : Int}

open PcsCode (batch product)

def Batch (e : Env) (m : Nat) : Prop :=
  ∀ i, i < m → e.tags "dx_" i ∧ e.tags "lbasis_" i

theorem Batch.live (h : Batch e m) (hs : s ∈ batch m) : e.Var s := by
  rcases List.mem_append.mp hs with h'|h'
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
    exact .number (by decide) (h j (List.mem_range.mp hj)).1
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
    exact .number (by decide) (h j (List.mem_range.mp hj)).2

theorem Batch.at (h : Batch e m) (hi : i < m + m) : e.Var ((batch m).getD i "") :=
  h.live (PcsText.getD_mem "" (by rwa [PcsText.batch_length]))

def bpEnv (a m n : Nat) := family (basisEnv a m m) "bp_" n

theorem batchRead (a m : Nat) : Batch (basisEnv a m m) m := fun _ hi =>
  ⟨.inr (family_cell _ _ hi), family_cell _ _ hi⟩

theorem bpRead (a m n : Nat) : Batch (bpEnv a m n) m :=
  fun i hi => ⟨.inr ((batchRead a m i hi).1),.inr ((batchRead a m i hi).2)⟩

theorem productAt (hi : 1 ≤ i) (hs : s ∈ batch m) :
    Step d (bpEnv a m i) [product (i,s)] (bpEnv a m (i+1)) := by
  have hf : ¬(basisEnv a m m).tags "bp_" i := by
    simp [basisEnv,diffEnv,rotEnv,rotBase,family,empty]
  unfold bpEnv
  rw [family_next]
  exact Step.put (by decide) (family_fresh hf)
    (op31 (by decide) rfl (named (by decide) (by decide) (family_cell _ _ (by omega)))
      (variableCheck (by decide) ((bpRead a m i).live hs)) (outer (by decide) (by decide)))

theorem prefixProducts (hm : 0 < m) :
    Step d (basisEnv a m m) (PcsCode.prefixProducts m) (bpEnv a m (batch m).length) := by
  apply Step.append (f := bpEnv a m 1)
  · have hf : ¬(basisEnv a m m).tags "bp_" 0 := by
      simp [basisEnv,diffEnv,rotEnv,rotBase,family,empty]
    unfold bpEnv
    rw [family_next _ _ 0,family_zero]
    exact Step.put (s := "bp_") (i := 0) (by decide) hf
      (variableCheck (by decide) ((batchRead a m).at (by omega)))
  · rw [← single_map]
    exact Step.enumDrop (bpEnv a m) (batch m) (by rw [PcsText.batch_length]; omega)
      (fun _ hi _ _ hs => productAt hi hs)

#assert_axioms prefixProducts [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
