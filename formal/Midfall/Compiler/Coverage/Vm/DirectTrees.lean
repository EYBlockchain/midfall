import Midfall.Compiler.Coverage.SyntaxAbstract
import Midfall.Compiler.Coverage.SyntaxOptimizerInput
import Midfall.Compiler.Coverage.Vm.Geometry

/-! A common memory proof for literal and optimized field trees and weighted writes at the verifier boundary. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission.DirectPass

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num Tree Write Build Layout)
open Direct.Structured (Bindings Output asTree)
open Vm.Execution (vkBase)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {B : Bindings} {O : Output} {db : Build}
  {i j d p q n m : Nat} {xs ys zs : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {s : S} {e a c : E} {t : Tree} {w : Write} {ws : List Write}
  {x : String} {post : Vars → Heap → Prop} {term : Vm.Term}

def High : Tree → Prop
  | .lit _ => True
  | .load p => boundary ≤ p
  | .plus x y | .times x y => High x ∧ High y
  | .neg x => High x

def Raised (ws : List Write) := ∀ w ∈ ws, boundary ≤ w.dst ∧ High w.rhs

theorem tree (ha : Writes.Shape d t) (hh : High t) :
    Free key boundary fs xs h t.emit (4*d+4) := by
  induction t generalizing d with
  | lit => exact (Atom.num _ (by omega)).free
  | load p =>
    have hp : Writes.Word p := ha.1
    exact (Atom.wordLoad (p := p) (n := 1) (.num p le_rfl) hh hp.2 le_rfl (by omega)).free
  | plus x y hx hy | times x y hx hy =>
    have he : max (Writes.depth x) (Writes.depth y) + 1 ≤ d := ha.2
    have hu : Writes.Reads x ∧ Writes.Reads y := ha.1
    have hv : High x ∧ High y := hh
    exact Free.three (n := 4 * (d-1) + 4) (by first | exact .inl rfl | exact .inr rfl)
      (hx ⟨hu.1,by omega⟩ hv.1) (hy ⟨hu.2,by omega⟩ hv.2)
      (Atom.num _ (by omega)).free (by omega) (by omega)
  | neg x hx =>
    have he : Writes.depth x + 2 ≤ d := ha.2
    exact Free.three (n := 4 * (d-2) + 7) (.inl rfl) (Atom.num _ (by omega)).free
      (Free.two (n := 4 * (d-2) + 4) rfl (Atom.num _ (by omega)).free
        (hx ⟨ha.1,by omega⟩ hh) (by omega) (by omega))
      (Atom.num _ (by omega)).free (by omega) (by omega)

theorem writes (ha : Writes.Valid d ws) (hh : Raised ws) :
    Runs key boundary fs xs h (ws.map Write.emit) (Keep xs) (4*d+10+ws.length) := by
  induction ws generalizing h with
  | nil => exact (Runs.nil rfl).cost (by omega)
  | cons w ws ih =>
    have hr := ha w List.mem_cons_self
    have hu := hh w List.mem_cons_self
    rw [List.map_cons,List.length_cons,←Nat.add_assoc]
    apply Exec.thenKeep (ys := xs)
    · apply Exec.cost (d := 4*d+7+1) _ (by omega)
      exact Free.store (n := 4*d+4) (Atom.num w.dst (by omega))
        (tree hr.2 hu.2) (by omega) (word_address hu.1 hr.1.2) le_rfl
    intro k
    exact ih (fun _ hw => ha _ (List.mem_cons_of_mem _ hw))
      (fun _ hw => hh _ (List.mem_cons_of_mem _ hw))

theorem high (hs : Writes.Storage l B n) (hv : boundary ≤ vkBase l)
    (ht : Direct.Structured.covered B term = true) : High (asTree term) := by
  induction term with
  | lit => trivial
  | load a =>
    obtain ⟨i,p⟩ := a
    have hp := of_decide_eq_true
      (show decide (i = 0 ∧ p < 2^256 ∧ p ∈ B.addresses) = true from ht)
    exact hv.trans ((Nat.le_add_right _ _).trans (hs.input p hp.2.2).1)
  | add x y hx hy | mul x y hx hy =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ht
    exact ⟨hx h₁,hy h₂⟩
  | neg x hx => exact hx ht

theorem good (hs : Writes.Storage l B n) (hv : boundary ≤ vkBase l)
    (ht : Writes.Good B d term) :
    Free key boundary fs xs h (asTree term).emit (4*d+4) :=
  tree (ht.shape hs.inputs) (high hs hv ht.1)

#assert_axioms tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms high [propext, Classical.choice, Quot.sound] native []
#assert_axioms good [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.DirectPass
