import Midfall.Compiler.Coverage.SyntaxEarlyLoop
import Midfall.Compiler.Coverage.SyntaxEarlyReturn

/-! Exact arithmetic for bounded pointers and conservative scalar results. -/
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


open Midfall.LoweringV3.BatchInvert (ofNat_sub_of_le)

theorem Atom.minus (ha : Atom key lim fs xs h a (.number (word p)) n)
    (hc : Atom key lim fs xs h c (.number (word q)) n) (hn : 1 ≤ n)
    (hle : q ≤ p) (hu : p < 2^256) (hd : n+3 ≤ d) :
    Atom key lim fs xs h (.builtin .sub [a,c]) (.number (word (p-q))) d := by
  apply Atom.binary ha hc hn _ hd
  unfold word
  rw [← ofNat_sub_of_le _ _ hle hu]
  rfl

theorem Atom.wordLoad (ha : Atom key boundary fs xs h a (.number (word p)) n)
    (hp : boundary ≤ p) (hu : p+32 ≤ 2^256) (hn : 1 ≤ n) (hd : n+2 ≤ d) :
    Atom key boundary fs xs h (.builtin .mload [a]) (read key h p) d := by
  have hh := ha.load hn (.inr (word_address hp hu)) hd
  rwa [word_nat (show p < 2^256 by omega)] at hh

theorem Free.modular {op : Op} (ho : op = .mulmod ∨ op = .addmod)
    (ha : Free key lim fs xs h a n) (hc : Free key lim fs xs h c n)
    (ht : Free key lim fs xs h t n) (hn : 1 ≤ n) (hd : n+4 ≤ d) :
    Atom key lim fs xs h (.builtin op [a,c,t]) .unknown d := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hc⟩ := hc
  obtain ⟨_,ht⟩ := ht
  apply Atom.ternary ha hc ht hn _ hd
  rcases ho with rfl | rfl <;> rfl

theorem Atom.falseEq (ha : Atom key lim fs xs h a (.number (word p)) n)
    (hc : Atom key lim fs xs h c (.number (word q)) n) (hn : 1 ≤ n)
    (hne : p ≠ q) (hp : p < 2^256) (hq : q < 2^256) (hd : n+3 ≤ d) :
    Atom key lim fs xs h (.builtin .eq [a,c]) (.number 0) d := by
  have hh : word p ≠ word q := fun he => hne
    ((word_nat hp).symm.trans ((congrArg BitVec.toNat he).trans (word_nat hq)))
  apply Atom.binary ha hc hn _ hd
  simp only [operate,Permissions.binary,b2w,hh,decide_false,ite_false]
  rfl

#assert_axioms Atom.minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.wordLoad [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.modular [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.falseEq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
