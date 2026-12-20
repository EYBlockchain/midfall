import Midfall.Compiler.Coverage.Flow.PcsSimEvalRun

/-! Different point sets give different ordered lists of symbolic rotation terms. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def point (l : Vm.Plan) (r : Int) := rotate l (.value r)

theorem byPower_succ {x w : Nat} :
    byPower (wordAt x) (wordAt w) (n+1) = .mul (byPower (wordAt x) (wordAt w) n) (wordAt w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [byPower,ih]
    rfl

theorem byPower_inj (h : byPower (wordAt n) (wordAt p) i = byPower (wordAt n) (wordAt q) j) :
    i = j ∧ (0 < j → p = q) := by
  induction j generalizing i with
  | zero =>
    cases i
    · exact ⟨rfl,by omega⟩
    · rw [byPower_succ] at h; cases h
  | succ j ih =>
    rw [byPower_succ] at h
    cases i
    · cases h
    · rw [byPower_succ] at h
      obtain ⟨h,h'⟩ := Vm.Term.mul.inj h
      cases h'
      exact ⟨congrArg Nat.succ (ih h).1,fun _ => rfl⟩

theorem omega_ne : header l .omega ≠ header l .omegaInv := by
  unfold Opening.header
  intro h
  exact (by decide +kernel : 32*VkHeaderSlot.omega.word ≠ 32*VkHeaderSlot.omegaInv.word)
    (Nat.add_left_cancel h)

theorem point_inj (l : Vm.Plan) : Function.Injective (point l) := by
  intro x y h
  simp only [point,rotate,Rotation.int] at h
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [hx,hy,↓reduceIte] at h <;> have ha := byPower_inj h
  · omega
  · exact (omega_ne (ha.2 (by omega))).elim
  · exact (omega_ne (ha.2 (by omega)).symm).elim
  · omega

theorem point_shape (l : Vm.Plan) (r : Int) :
    point l r = wordAt (pn l.memory.xMptr) ∨ ∃ a b, point l r = .mul a b := by
  simp only [point,rotate,Rotation.int]
  by_cases hr : 0 ≤ r <;> simp only [hr,↓reduceIte]
  · cases r.toNat
    · exact .inl rfl
    · exact .inr ⟨_,_,byPower_succ⟩
  · cases r.natAbs
    · exact .inl rfl
    · exact .inr ⟨_,_,byPower_succ⟩

theorem point_ne (hx : pn l.memory.xMptr ≠ pn l.memory.x3Mptr) :
    point l r₀' ≠ x3At l := by
  intro h
  rcases point_shape l r₀' with ht|⟨_,_,ht⟩
  · exact hx (Prod.mk.inj (Vm.Term.load.inj (ht.symm.trans h))).2
  · rw [ht] at h; cases h

theorem point_diff : minus (point l r₀') a₀ = .add (point l r₀') (.neg a₀) := by
  rcases point_shape l r₀' with ht|⟨_,_,ht⟩ <;> rw [ht] <;> rfl

#assert_axioms point_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_ne [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
