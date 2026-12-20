import Midfall.Compiler.Coverage.SyntaxLoops
import Midfall.Compiler.Coverage.SyntaxEngineFuel

/-! Exact arithmetic for bounded addresses and one-word results with arbitrary data. -/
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

def Keep (xs ys : Vars) (_ : Heap) : Prop := ys = xs

def Single (vs : Values) (_ : Heap) := ∃ v, vs = [v]

def Free (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (e : E) (n : Nat) :=
  ∃ v, Atom key lim fs xs h e v n

theorem word_nat (hp : p < 2^256) : (word p).toNat = p :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hp)

theorem word_range (hp : Range lim p q) (hb : p < 2^256) (hq : q < 2^256) :
    Range lim (word p).toNat (word q).toNat := by rw [word_nat hb,word_nat hq]; exact hp

theorem word_address (hp : boundary ≤ p) (hu : p + 32 ≤ 2^256) :
    Range boundary (word p).toNat 32 := by
  rw [word_nat (by omega)]
  exact .inr (.inr ⟨hp,hu⟩)

theorem Atom.plus (ha : Atom key lim fs xs h a (.number (word p)) n)
    (hb : Atom key lim fs xs h c (.number (word q)) n) (hn : 1 ≤ n) (hw : n+3 ≤ d) :
    Atom key lim fs xs h (.builtin .add [a,c]) (.number (word (p+q))) d := by
  apply Atom.binary ha hb hn _ hw
  change done [Value.number (word p + word q)] h = _
  rw [show word p + word q = word (p+q) from (BitVec.ofNat_add p q).symm]

theorem Atom.lt (ha : Atom key lim fs xs h a (.number (word p)) n)
    (hb : Atom key lim fs xs h c (.number (word q)) n) (hn : 1 ≤ n)
    (hp : p < 2^256) (hq : q < 2^256) (hw : n+3 ≤ d) :
    Atom key lim fs xs h (.builtin .lt [a,c]) (.number (if p < q then 1 else 0)) d := by
  apply Atom.binary ha hb hn _ hw
  simp only [operate,Permissions.binary,b2w,BitVec.ult,word_nat hp,word_nat hq,decide_eq_true_eq]

theorem Atom.free (ha : Atom key lim fs xs h a v n) : Free key lim fs xs h a n := ⟨v,ha⟩

theorem Free.cost (ha : Free key lim fs xs h a n) (hn : n ≤ d) :
    Free key lim fs xs h a d := by
  obtain ⟨v,hv⟩ := ha
  exact ⟨v,hv.cost hn⟩

theorem Free.single (ha : Free key lim fs xs h a n) : Eval key lim fs xs h a Single n := by
  obtain ⟨v,hv⟩ := ha
  exact Eval.weaken hv (fun _ _ h => ⟨v,h.1⟩) le_rfl

theorem Free.var (hx : x ∈ keys xs) (hn : 1 ≤ n) : Free key lim fs xs h (.var x) n := by
  obtain ⟨v,hv⟩ := get_of_key hx
  exact ⟨v,.var hv hn⟩

#assert_axioms word_nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_range [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.lt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.cost [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.var [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
