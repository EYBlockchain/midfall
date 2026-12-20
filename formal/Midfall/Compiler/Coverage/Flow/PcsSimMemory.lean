import Midfall.Compiler.Coverage.Flow.PcsSimSeries

/-! Footprints for symbolic memory updates. A protected cell may have any positive byte width. -/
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


variable {α β γ : Opening.Heap} {cell cell' : Opening.Cell} {point : Opening.Point}
    {val : Vm.Execution.Value} {l : Vm.Plan}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def Outside (p n q m : Nat) : Prop := p+n ≤ q ∨ q+m ≤ p
def Encloses (p n q m : Nat) : Prop := p ≤ q ∧ q+m ≤ p+n

theorem Safe.inside (hp : Safe p n) (hq : Encloses p n q m) : Safe q m :=
  ⟨hp.1.trans hq.1,hq.2.trans_lt hp.2⟩

theorem Outside.symm (h : Outside p n q m) : Outside q m p n := Or.symm h

theorem Outside.shrink (h : Outside p n q m) (hh : Encloses q m i j) :
    Outside p n i j := h.imp (·.trans hh.1) (hh.2.trans ·)

theorem Encloses.trans (h : Encloses p n q m) (hh : Encloses q m i j) : Encloses p n i j :=
  ⟨h.1.trans hh.1,hh.2.trans h.2⟩

def Still (α β : Opening.Heap) (p n : Nat) : Prop :=
  ∀ c : Opening.Cell, c.bytes = n → α.lookup p = some c → β.lookup p = some c

theorem Still.refl : Still α α p n := fun _ _ h => h

theorem Still.trans (h : Still α β p n) (h' : Still β γ p n) : Still α γ p n :=
  fun c hc he => h' c hc (h c hc he)

theorem Still.load (h : Still α β p 32) (he : Opening.load α p = some val) :
    Opening.load β p = some val := by
  unfold Opening.load at he ⊢
  split at he
  next hx => rw [h _ rfl hx]; exact he
  contradiction

theorem Still.pointAt (h : Still α β p 128) (he : Opening.pointAt α p = some point) :
    Opening.pointAt β p = some point := by
  unfold Opening.pointAt at he ⊢
  split at he
  next hx => rw [h _ rfl hx]; exact he
  contradiction

theorem forget_lookup (ha : α.lookup p = some cell) (hp : Outside p cell.bytes q m) :
    (Opening.forget α q m).lookup p = some cell := by
  induction α with
  | nil => cases ha
  | cons a α ih =>
    rcases a with ⟨i,c⟩
    by_cases hi : i = p
    · subst i
      simp only [List.lookup_cons,beq_self_eq_true] at ha
      cases ha
      rw [Opening.forget,List.filter_cons]
      split
      · simp
      next he => exact False.elim (he (decide_eq_true hp))
    · have hn : (p == i) = false := by simp [Ne.symm hi]
      have hh : α.lookup p = some cell := by simpa only [List.lookup_cons,hn] using ha
      rw [Opening.forget,List.filter_cons]
      split
      · rw [List.lookup_cons,hn]
        exact ih hh
      · exact ih hh

theorem Still.forgot (hp : Outside p n q m) : Still α (Opening.forget α q m) p n :=
  fun _ hc he => forget_lookup he (hc.symm ▸ hp)

theorem Still.insert (hn : 0 < n) (hm : 0 < cell.bytes) (hp : Outside p n q cell.bytes) :
    Still α (Opening.insert α q cell) p n := by
  have hh : p ≠ q := by unfold Outside at hp; omega
  intro c hc he
  rw [Opening.insert,List.lookup_cons,show (p == q) = false by simp [hh]]
  exact (Still.forgot hp) c hc he

theorem at_insert : (Opening.insert α p cell).lookup p = some cell := by
  simp [Opening.insert]

theorem load_insert : Opening.load (Opening.insert α p (.word val)) p = some val := by
  rw [Opening.load,at_insert]

theorem point_insert : Opening.pointAt (Opening.insert α p (.point point)) p = some point := by
  rw [Opening.pointAt,at_insert]

#assert_axioms Still.insert [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
