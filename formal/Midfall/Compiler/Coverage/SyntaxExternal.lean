import Midfall.Compiler.Coverage.SyntaxInverseBlock

/-! Recover both helper assumptions from successful routine checks and scratch bounds. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}


open YulSemantics (hoist)
variable {gasN tm : Nat} {whole : Body} {cell : Cell}

def SavesInverse (key : Option (List UInt8)) (fs : Funs) (cell : Cell) :=
  ∀ n, 128 ≤ n → ∀ v h, Saved cell h →
    Finishes (applyFun (engine key boundary n) fs "scalar_inv" [v] h)
      (fun vs k => vs = [.unknown] ∧ Saved cell k)

theorem SavesInverse.push (hh : SavesInverse key fs cell) : SavesInverse key ([] :: fs) cell := by
  intro n hn v h hs
  exact hh n hn v h hs

theorem fails (hp : Decider.Routine.parserCheck tm whole = true) :
    Fails key [hoist evm whole] := by
  simp only [Decider.Routine.parserCheck,Bool.and_eq_true] at hp
  exact Fails.of_resolve (Resolves.checked hp.1.1.1.1)

theorem helpers (hp : Decider.Routine.parserCheck tm whole = true)
    (hi : Decider.Routine.inverseCheck p gasN whole = true)
    (hl : boundary ≤ p) (ha : Away cell p 192) :
    External key [hoist evm whole] ∧ SavesInverse key [hoist evm whole] cell := by
  have ff := fails (key := key) hp
  simp only [Decider.Routine.inverseCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hr := Resolves.checked hi.2
  refine ⟨⟨fun n hn => ff n (by omega),?_⟩,?_⟩
  · intro n hn v h
    exact (Inverse.run (v := v) (h := h) (Frame.any hl hi.1.le) trivial ff
      (d := n) (by omega) hr).weaken (fun _ _ hh => hh.1)
  · intro n hn v h hs
    exact Inverse.run (Frame.saved hl hi.1.le ha) hs ff (by omega) hr

#assert_axioms SavesInverse.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms fails [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
