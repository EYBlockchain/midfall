import Midfall.Compiler.Coverage.Abstraction.Frame

/-! Every successful field-level operator has a matching public evaluator operation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

namespace Abstraction

open Midfall.Yul Midfall.Assumptions
open YulSemantics (hoist lookupFun selectSwitch)
open YulSemantics.EVM
open Vm.Execution (Code Machine Context Engine Expr Stmt Block Opcode Value Locals Cells)
open Evaluator (Window)
open Permissions (Funs Vars)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {d n k p : Nat} {a : Window} {c : Context} {s t u : Machine}
  {x y z v : Value} {xs ys : Locals} {fs : Funs} {w : U256}
  {e : Expr} {es : List Expr} {vs : List Value} {j : Stmt} {b : Block} {op : Opcode}
  {h : Cells} {floor : Nat}

open Vm.Execution (lookup_mem unary binary binaryWords ternary builtin)

theorem read (hi : Inputs floor a c) (hs : Writes floor a h)
    (hr : Vm.Execution.read c.fields c.fixed h p = some v) :
    floor ≤ p ∧ p+32 ≤ 2^256 ∧ a.read p = erase v := by
  unfold Vm.Execution.read at hr
  split at hr
  · rename_i u hu
    have hp := hs _ (lookup_mem hu)
    cases hr
    exact ⟨hp.1,hp.2.1,unknown hp⟩
  · split at hr
    · split at hr
      · rename_i w hw
        cases hr
        exact hi.fixed _ (lookup_mem hw)
      · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hr
        obtain ⟨h1,h2,h3⟩ := hi.fields _ (lookup_mem hx)
        exact ⟨h1,h2,by rw [Window.read,ite_eq_right (show ¬a.Inside p from h3)]; rfl⟩
    · contradiction

theorem concrete (h : x.concrete = some w) : x = .lit w := by
  cases x <;> cases h
  rfl

theorem one (hi : Inputs floor a c) (hs : Writes floor a h)
    (src : unary c.fields c.fixed h op x = some v) :
    Evaluator.Replay.read floor a op [erase x] = some (erase v) := by
  obtain ⟨w,hw,hr⟩ := Option.bind_eq_some_iff.mp src
  obtain rfl := concrete hw
  split at hr
  · subst op
    obtain ⟨h1,h2,h3⟩ := read hi hs hr
    rw [erase,Evaluator.Replay.read,ite_eq_left ⟨rfl,h1,h2⟩,h3]
  · split at hr
    · subst op
      cases hr; rfl
    · contradiction

theorem two (floor : Nat) (a : Window)
    (src : binary op x y = some v) :
    Evaluator.Replay.read floor a op [erase x,erase y] = some (erase v) := by
  obtain ⟨w,hw,hr⟩ := Option.bind_eq_some_iff.mp src
  obtain rfl := concrete hw
  cases y with
  | lit q =>
    change binaryWords op w q = some v at hr
    obtain ⟨k,hk,hr⟩ := Option.bind_eq_some_iff.mp hr
    split at hr
    · rename_i he
      cases hr
      simp only [erase,Evaluator.Replay.read,hk,bind,Option.bind,ite_eq_left he]
      rfl
    · contradiction
  | field u | minus u =>
    by_cases he : op = .sub ∧ w = Vm.Execution.modulus
    · obtain ⟨rfl,rfl⟩ := he
      cases hr; rfl
    · simp only [ite_eq_right he] at hr; contradiction

theorem three (floor : Nat) (a : Window) (hr : ternary op x y z = some v) :
    Evaluator.Replay.read floor a op [erase x,erase y,erase z] = some (erase v) := by
  unfold ternary at hr
  split at hr
  · split at hr
    · subst op; cases hr; rw [Evaluator.Replay.read]; rfl
    · split at hr
      · subst op; cases hr; rw [Evaluator.Replay.read]; rfl
      · contradiction
  · contradiction

theorem supply (hi : Inputs floor a c) (hs : Writes floor a h)
    (hr : Vm.Execution.builtin c.fields c.fixed h op vs = some v) :
    vs.length ≤ 3 ∧ Evaluator.Replay.read floor a op (vs.map erase) = some (erase v) := by
  unfold Vm.Execution.builtin at hr
  split at hr
  · exact ⟨by simp,one hi hs hr⟩
  · exact ⟨by simp,two floor a hr⟩
  · exact ⟨by simp,three floor a hr⟩
  · contradiction

end Abstraction


#assert_axioms Abstraction.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.three [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.supply [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
