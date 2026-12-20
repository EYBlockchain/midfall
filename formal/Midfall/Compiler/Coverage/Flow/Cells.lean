import Midfall.Compiler.Coverage.Flow.Site

/-! Persistent memory footprints, independent of transcript timing. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

abbrev Cell := Nat × Nat

def owned : Slot → List Cell
  | .point d => [(d,128)]
  | .eval d | .challenge d => [(d,32)]
  | .qeval _ => []
  | .cut d a _ => [(d,32),(a,32)]

def cells (ss : List Slot) := ss.flatMap owned
def disjoint (a b : Cell) : Prop := Away a.1 a.2 b.1 b.2

structure Reserved (a b : Nat) (xs : List Cell) : Prop where
  separate : xs.Pairwise disjoint
  bounds : ∀ x ∈ xs, a ≤ x.1 ∧ x.1+x.2 ≤ b

variable {a b c d m n : Nat} {xs ys : List Cell} {ss ts : List Slot}

theorem cells_append (ss ts : List Slot) : cells (ss ++ ts) = cells ss ++ cells ts := by
  simp [cells]

theorem cells_cons (s : Slot) (ss : List Slot) : cells (s::ss) = owned s ++ cells ss := rfl

theorem Reserved.nil (a b : Nat) : Reserved a b [] := ⟨.nil,by simp⟩

theorem Reserved.unit (a n : Nat) : Reserved a (a+n) [(a,n)] := by
  constructor <;> simp

theorem Reserved.expand (h : Reserved a b xs) (hc : c ≤ a) (hd : b ≤ d) : Reserved c d xs :=
  ⟨h.separate,fun _ hx => ⟨hc.trans (h.bounds _ hx).1,(h.bounds _ hx).2.trans hd⟩⟩

theorem Reserved.join (h : Reserved a b xs) (g : Reserved b c ys)
    (hl : a ≤ b) (hr : b ≤ c) : Reserved a c (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨h.separate,g.separate,fun x hx y hy =>
    Or.inl ((h.bounds x hx).2.trans (g.bounds y hy).1)⟩,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hh|hh
  · exact (h.expand le_rfl hr).bounds _ hh
  · exact (g.expand hl le_rfl).bounds _ hh

theorem Reserved.perm (h : Reserved a b xs) (hp : xs.Perm ys) : Reserved a b ys :=
  ⟨hp.pairwise h.separate (fun {_ _} h => Or.symm h),fun y hy => h.bounds y (hp.mem_iff.mpr hy)⟩

theorem points_free (a k : Nat) : Reserved a (a+128*k) (cells (pointSlots a k)) := by
  induction k generalizing a with
  | zero => exact Reserved.nil _ _
  | succ k ih =>
    rw [pointSlots,cells_cons,stride_succ,← Nat.add_assoc]
    exact (Reserved.unit a 128).join (ih _) (by omega) (by omega)

theorem fields_free (a k : Nat) : Reserved a (a+32*k) (cells (fieldSlots .eval a k)) := by
  induction k generalizing a with
  | zero => exact Reserved.nil _ _
  | succ k ih =>
    rw [fieldSlots,cells_cons,stride_succ,← Nat.add_assoc]
    exact (Reserved.unit a 32).join (ih _) (by omega) (by omega)

theorem q_empty (a k : Nat) : cells (fieldSlots .qeval a k) = [] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [fieldSlots,cells_cons,ih]; rfl

theorem points_add (a n m : Nat) :
    pointSlots a (n+m) = pointSlots a n ++ pointSlots (a+128*n) m := by
  induction n generalizing a with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,pointSlots,ih,pointSlots,List.cons_append,stride_succ,← Nat.add_assoc]

theorem group_perm (a b : Nat) (ns : List Nat) :
    (cells (pointSlots a ns.sum) ++ cells (pointSlots b ns.length)).Perm (cells (groupSlots a b ns)) := by
  induction ns generalizing a b with
  | nil => exact List.Perm.refl []
  | cons k ns ih =>
    have hi := (ih (a+128*k) (b+128)).symm
    rw [List.sum_cons,List.length_cons,points_add,pointSlots,groupSlots,
      cells_append,cells_append,cells_cons,cells_cons]
    apply List.perm_iff_count.mpr
    intro z
    have hz := List.perm_iff_count.mp hi z
    simp only [List.count_append] at hz ⊢
    omega

theorem groups_free (a : Nat) (ns : List Nat) :
    Reserved a (a+128*ns.sum+128*ns.length) (cells (groupSlots a (a+128*ns.sum) ns)) :=
  ((points_free a ns.sum).join (points_free _ _) (by omega) (by omega)).perm (group_perm a _ ns)

#assert_axioms groups_free [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
