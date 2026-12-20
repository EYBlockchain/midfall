import Midfall.Compiler.Coverage.SyntaxKeep

/-! A value that never serves as an address need not be known to the abstract interpreter. -/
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

def OneOp : Op → Bool
  | .iszero | .not | .calldataload | .extcodesize | .extcodehash => true
  | _ => false

def TwoOp : Op → Bool
  | .add | .sub | .mul | .div | .mod | .lt | .gt | .eq | .and | .or | .xor | .byte | .shl | .shr => true
  | _ => false

theorem single_op {op : Op} (ho : OneOp op = true) (u : Value) :
    ∃ v, operate key lim h op [u] = done [v] h := by
  cases op <;> try contradiction
  all_goals cases u <;> exact ⟨_,rfl⟩

theorem pair_op {op : Op} (ho : TwoOp op = true) (u v : Value) :
    ∃ t, operate key lim h op [u,v] = done [t] h := by
  cases op <;> try contradiction
  all_goals cases u <;> cases v <;> exact ⟨_,rfl⟩

theorem Free.one {op : Op} (ho : OneOp op = true) (ha : Free key lim fs xs h a n)
    (hn : 1 ≤ n) (hw : n+2 ≤ d) : Free key lim fs xs h (.builtin op [a]) d := by
  obtain ⟨u,hv⟩ := ha
  obtain ⟨_,hp⟩ := single_op (key := key) (lim := lim) (h := h) ho u
  exact ⟨_,Atom.unary hv hn hp hw⟩

theorem Free.two {op : Op} (ho : TwoOp op = true) (ha : Free key lim fs xs h a n)
    (hc : Free key lim fs xs h c n) (hn : 1 ≤ n) (hw : n+3 ≤ d) :
    Free key lim fs xs h (.builtin op [a,c]) d := by
  obtain ⟨u,hv⟩ := ha
  obtain ⟨v,hz⟩ := hc
  obtain ⟨_,hp⟩ := pair_op (key := key) (lim := lim) (h := h) ho u v
  exact ⟨_,Atom.binary hv hz hn hp hw⟩

theorem Free.three {op : Op} (ho : op = .addmod ∨ op = .mulmod)
    (ha : Free key lim fs xs h a n) (hc : Free key lim fs xs h c n)
    (hf : Free key lim fs xs h f n) (hn : 1 ≤ n) (hw : n+4 ≤ d) :
    Free key lim fs xs h (.builtin op [a,c,f]) d := by
  obtain ⟨_,hv⟩ := ha
  obtain ⟨_,hz⟩ := hc
  obtain ⟨_,ht⟩ := hf
  exact ⟨.unknown,Atom.ternary hv hz ht hn (by rcases ho with rfl|rfl <;> rfl) hw⟩

theorem Free.store {p₀ : U256} (ha : Atom key lim fs xs h a (.number p₀) n)
    (hc : Free key lim fs xs h c n) (hn : 1 ≤ n) (hr : Range lim p₀.toNat 32) (hw : n+3 ≤ d) :
    Exec key lim fs xs h (.exprStmt (.builtin .mstore [a,c])) (Keep xs) (d+1) := by
  obtain ⟨_,hv⟩ := hc
  exact Exec.keep (Eval.store ha hv hn hr hw)

#assert_axioms single_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.three [propext, Classical.choice, Quot.sound] native []
#assert_axioms Free.store [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
