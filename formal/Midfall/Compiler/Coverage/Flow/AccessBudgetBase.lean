import Midfall.Compiler.Coverage.Flow.PcsSimTotal

/-! Inlining contract constants does not change statement counts. Each emitted list has a uniform bound. -/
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

open Syntax.Typing (mapStmt mapRaw)

theorem mapped (d : Nat) (cs : Source.Table) (b : Body) :
    count d (mapRaw d cs b) = count d b := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    have hh (s : S) :
        Budget.inside (count d) (mapStmt (mapRaw d cs) cs s) = Budget.inside (count d) s := by
      cases s <;> simp only [mapStmt,Budget.inside,ih]
      rename_i e bs alt
      simp only [List.map_map,Function.comp_def,ih]
      cases alt <;> simp only [Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,ih]
    simp only [count,mapRaw,List.map_map,Function.comp_def,hh]

theorem flatBound (d : Nat) (f : α → Body)
    (hf : ∀ x ∈ xs, count d (f x) ≤ n) :
    count d (xs.flatMap f) ≤ xs.length * n := by
  induction xs with
  | nil => simp [Budget.nil]
  | cons x xs ih =>
    rw [List.flatMap_cons,Budget.append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))) (hf x List.mem_cons_self)

theorem simple (f : α → S) (hf : ∀ x, Budget.inside (count d) (f x) = 0) :
    count (d+1) (xs.map f) = xs.length := by
  induction xs with
  | nil => exact Budget.nil _
  | cons x xs ih => rw [List.map_cons,Budget.cons,hf,ih,List.length_cons]; omega

theorem enumLen (xs : List α) : (enumIdx xs).length = xs.length := by
  simp [enumIdx]

theorem enumMem {x : α} (hx : (i,x) ∈ enumIdx xs) : x ∈ xs := (List.of_mem_zip hx).2

theorem usingBound (d : Nat) (xs : List α) (f : α → Body)
    (hm : xs.length ≤ i) (hf : ∀ x ∈ xs, count d (f x) ≤ n) :
    count d (xs.flatMap f) ≤ i * n :=
  (flatBound d f hf).trans (Nat.mul_le_mul_right n hm)

#assert_axioms mapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms flatBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms simple [propext, Classical.choice, Quot.sound] native []
#assert_axioms enumLen [propext, Classical.choice, Quot.sound] native []
#assert_axioms enumMem [propext, Classical.choice, Quot.sound] native []
#assert_axioms usingBound [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
