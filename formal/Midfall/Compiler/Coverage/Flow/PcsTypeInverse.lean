import Midfall.Compiler.Coverage.Flow.PcsTypeBatch

/-! The backward batch inversion introduces each inverse once and keeps the prefix table live. -/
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

open PcsCode (batch inverse invName)

def qEnv (a m : Nat) := (bpEnv a m (m+m)).add "bq"

def revEnv (a m i : Nat) : Env :=
  let e := qEnv a m
  e.set (fun t j => (t = "dx_inv_" ∧ j < m ∧ i ≤ j) ∨
    (t = "lbasis_inv_" ∧ j < m ∧ i ≤ m + j) ∨ e.tags t j)

theorem revStart (a m : Nat) : revEnv a m (m+m) = qEnv a m := by
  unfold revEnv Env.set
  suffices (fun t j => (t = "dx_inv_" ∧ j < m ∧ m+m ≤ j) ∨
    (t = "lbasis_inv_" ∧ j < m ∧ m+m ≤ m+j) ∨ (qEnv a m).tags t j) =
      (qEnv a m).tags by simp only [this]
  funext t j
  apply propext
  exact ⟨fun h => by rcases h with ⟨_,h,h'⟩|⟨_,h,h'⟩|h <;> first | exact h | omega,
    fun h => .inr (.inr h)⟩

theorem revNext (a : Nat) (hi : i < m) :
    revEnv a m i = (revEnv a m (i+1)).put "dx_inv_" i := by
  simp only [revEnv,Env.set,Env.put]
  congr 1
  funext t j
  apply propext
  unfold mark
  grind

theorem revMore (a : Nat) (hl : m ≤ i) (hi : i < m+m) :
    revEnv a m i = (revEnv a m (i+1)).put "lbasis_inv_" (i-m) := by
  simp only [revEnv,Env.set,Env.put]
  congr 1
  funext t j
  apply propext
  unfold mark
  grind

theorem introduce (hi : i < m+m) (hx : Check (revEnv a m (i+1)) 0 1 x) :
    Step d (revEnv a m (i+1)) [ylet (invName m i) x] (revEnv a m i) := by
  unfold invName
  split
  next h =>
    rw [revNext a h]
    exact Step.put (by decide)
      (by simp [revEnv,Env.set,qEnv,Env.add,bpEnv,basisEnv,diffEnv,rotEnv,rotBase,family,empty]) hx
  next h =>
    rw [revMore a (by omega : m ≤ i) hi]
    exact Step.put (by decide)
      (by simp [revEnv,Env.set,qEnv,Env.add,bpEnv,basisEnv,diffEnv,rotEnv,rotBase,family,empty]
          omega) hx

theorem revRead (a m n : Nat) : Batch (revEnv a m n) m :=
  fun i hi => ⟨.inr (.inr ((bpRead a m (m+m) i hi).1)),
    .inr (.inr ((bpRead a m (m+m) i hi).2))⟩

theorem inverseAt (hi : 1 ≤ i) (hi' : i < m+m) :
    Step d (revEnv a m (i+1)) (inverse m i) (revEnv a m i) := by
  have ht : (revEnv a m (i+1)).tags "bp_" (i-1) :=
    .inr (.inr (family_cell _ _ (by omega)))
  exact Step.cons (introduce hi'
    (op31 (by decide) rfl (fixed (by decide) List.mem_cons_self)
      (named (by decide) (by decide) ht) (outer (by decide) (by decide))))
    (Step.assign (.fix List.mem_cons_self) (by decide)
      (op31 (by decide) rfl (fixed (by decide) List.mem_cons_self)
        (variableCheck (by decide) ((revRead a m i).at hi'))
        (outer (by decide) (by decide))))

#assert_axioms inverseAt [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
