import Midfall.Compiler.Coverage.SyntaxWeightsInvert

/-! Bound a scalar accumulation loop whose body leaves the abstract heap unchanged. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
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

open Weights.Config (omega first weight count stop zero limit publicStop start square squareTest
  squarePost squareBody sweep sweepInit sweepTest sweepBody sweepPost denomExpr weightExpr
  batchArgs conditional invert blind blindTest blindInit blindPost blindBody instanceInit
  instanceTest instancePost instanceBody evaluateInstance save failure)
open Keys (Active)
variable {cell : Cell} {W : Weights.Config} {gp xx xn root common flag suc base : Value}
  {cs : Source.Table} {zs : Vars}

variable {second : Bool}


def AtVal (state : Nat → Value → Vars) (h : Heap) (i : Nat) (ys : Vars) (k : Heap) :=
  (∃ v, ys = state i v) ∧ k = h

theorem scan {adv : Body} (state : Nat → Value → Vars)
    (ht : ∀ i, i ≤ n → ∀ v, Atom key boundary fs (state i v) h e
      (.number (if i < n then 1 else 0)) 48)
    (hb : ∀ i, i < n → ∀ v, Exec key boundary fs (state i v) h
      (.block b) (Exact (state i .unknown) h) 48)
    (hp : ∀ i, i < n → ∀ v, Exec key boundary fs (state i v) h
      (.block adv) (Exact (state (i+1) v) h) 48) :
    Iter key boundary fs (state 0 v) h e adv b (AtVal state h n) (48+n+1) := by
  apply Iter.walk (AtVal state h) (AtVal state h)
  · rintro i hi _ _ ⟨⟨z,rfl⟩,rfl⟩
    have hc := ht i hi.le z
    rw [ite_eq_left hi] at hc
    exact ⟨1,hc,by decide⟩
  · rintro i hi _ _ ⟨⟨z,rfl⟩,rfl⟩
    exact (hb i hi z).weaken (fun _ _ h' => ⟨⟨.unknown,h'.1⟩,h'.2⟩) le_rfl
  · rintro i hi _ _ ⟨⟨z,rfl⟩,rfl⟩
    exact (hp i hi z).weaken (fun _ _ h' => ⟨⟨z,h'.1⟩,h'.2⟩) le_rfl
  · rintro _ _ ⟨⟨z,rfl⟩,rfl⟩
    have hc := ht n le_rfl z
    rw [ite_eq_right (lt_irrefl _)] at hc
    exact ⟨hc,⟨z,rfl⟩,rfl⟩
  · exact ⟨⟨v,rfl⟩,rfl⟩

theorem compare_index (ha : Atom key boundary fs xs h a (.number (word p)) 4)
    (hc : Atom key boundary fs xs h c (.number (word q)) 4)
    (hp : p < 2^256) (hq : q < 2^256) (he : p < q ↔ i < n) :
    Atom key boundary fs xs h (.builtin .lt [a,c]) (.number (if i < n then 1 else 0)) 48 := by
  have hh := Atom.lt ha hc (by decide) hp hq (d := 48) (by decide)
  simpa only [he] using hh

#assert_axioms scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_index [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
