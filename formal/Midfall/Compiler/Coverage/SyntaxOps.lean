import Midfall.Compiler.Coverage.SyntaxExprs

/-! Built-in memory operations check all concrete ranges, even when values are abstract. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

variable {a b c s t : E} {u w z : Value} {p q len : U256}
  {post : Values → Heap → Prop} {op : Op} {es : List E}

theorem Eval.operands (hn : 1 ≤ n)
    (he : List.Forall₂ (fun e v => Atom key lim fs xs h e v n) es vs)
    (hop : Finishes (operate key lim h op vs) post) (hw : n + es.length + 1 ≤ d) :
    Eval key lim fs xs h (.builtin op es) post d := by
  refine Eval.cost (Eval.builtin (Args.exact hn he) ?_) hw
  rintro _ _ ⟨rfl,rfl⟩
  exact hop

theorem Atom.unary (ha : Atom key lim fs xs h a u n) (hn : 1 ≤ n)
    (hop : operate key lim h op [u] = done [v] h) (hw : n+2 ≤ d) :
    Atom key lim fs xs h (.builtin op [a]) v d :=
  Atom.builtin hn (.cons ha .nil) hop hw

theorem Atom.binary (ha : Atom key lim fs xs h a u n) (hb : Atom key lim fs xs h b w n)
    (hn : 1 ≤ n) (hop : operate key lim h op [u,w] = done [v] h) (hw : n+3 ≤ d) :
    Atom key lim fs xs h (.builtin op [a,b]) v d :=
  Atom.builtin hn (.cons ha (.cons hb .nil)) hop hw

theorem Atom.ternary (ha : Atom key lim fs xs h a u n) (hb : Atom key lim fs xs h b w n)
    (hc : Atom key lim fs xs h c z n) (hn : 1 ≤ n)
    (hop : operate key lim h op [u,w,z] = done [v] h) (hw : n+4 ≤ d) :
    Atom key lim fs xs h (.builtin op [a,b,c]) v d :=
  Atom.builtin hn (.cons ha (.cons hb (.cons hc .nil))) hop hw

theorem Atom.load (ha : Atom key lim fs xs h a (.number p) n) (hn : 1 ≤ n)
    (hr : Load lim p.toNat) (hw : n+2 ≤ d) :
    Atom key lim fs xs h (.builtin .mload [a]) (read key h p.toNat) d :=
  Atom.unary ha hn (by simp only [operate,opLoad,hr,ite_true]) hw

theorem Eval.store (ha : Atom key lim fs xs h a (.number p) n) (hb : Atom key lim fs xs h b w n)
    (hn : 1 ≤ n) (hr : Range lim p.toNat 32) (hw : n+3 ≤ d) :
    Eval key lim fs xs h (.builtin .mstore [a,b])
      (fun vs k => vs = [] ∧ k = Permissions.store h p.toNat w) d := by
  refine Eval.operands hn (.cons ha (.cons hb .nil)) ?_ hw
  simp only [operate,opStore,hr,ite_true]
  exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem Eval.copy (ha : Atom key lim fs xs h a (.number p) n)
    (hb : Atom key lim fs xs h b (.number q) n)
    (hc : Atom key lim fs xs h c (.number len) n)
    (hn : 1 ≤ n) (hd : Range lim p.toNat len.toNat) (hs : Range lim q.toNat len.toNat)
    (hw : n+4 ≤ d) :
    Eval key lim fs xs h (.builtin .mcopy [a,b,c])
      (fun vs k => vs = [] ∧ k = forget h p.toNat len.toNat) d := by
  refine Eval.operands hn (.cons ha (.cons hb (.cons hc .nil))) ?_ hw
  simp only [operate,opMove,hd,hs,and_self,ite_true]
  exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem Eval.callData (ha : Atom key lim fs xs h a (.number p) n)
    (hb : Atom key lim fs xs h b w n)
    (hc : Atom key lim fs xs h c (.number len) n)
    (hn : 1 ≤ n) (hd : Range lim p.toNat len.toNat) (hw : n+4 ≤ d) :
    Eval key lim fs xs h (.builtin .calldatacopy [a,b,c])
      (fun vs k => vs = [] ∧ k = forget h p.toNat len.toNat) d := by
  refine Eval.operands hn (.cons ha (.cons hb (.cons hc .nil))) ?_ hw
  simp only [operate,opArgs,hd,ite_true]
  exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem Eval.staticcall {g j : E} {len' : U256}
    (hg : Atom key lim fs xs h g u n) (hj : Atom key lim fs xs h j w n)
    (ha : Atom key lim fs xs h a (.number p) n) (hb : Atom key lim fs xs h b (.number len) n)
    (hs : Atom key lim fs xs h s (.number q) n) (ht : Atom key lim fs xs h t (.number len') n)
    (hn : 1 ≤ n) (hi : Range lim p.toNat len.toNat) (ho : Range lim q.toNat len'.toNat)
    (hw : n+7 ≤ d) :
    Eval key lim fs xs h (.builtin .staticcall [g,j,a,b,s,t])
      (fun vs k => vs = [.unknown] ∧ k = forget h q.toNat len'.toNat) d := by
  refine Eval.operands hn (.cons hg (.cons hj (.cons ha (.cons hb (.cons hs (.cons ht .nil)))))) ?_ hw
  simp only [operate,opCall,hi,ho,and_self,ite_true]
  exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem External.failure (env : External key fs) (ha : Atom key boundary fs xs h a u n)
    (hn : 128 ≤ n) (hw : n+2 ≤ d) :
    Eval key boundary fs xs h (.call "fail" [a]) post d := by
  refine Eval.cost (Eval.call (Args.exact (show 1 ≤ n by omega) (.cons ha .nil)) ?_) hw
  rintro w h' _ _ ⟨rfl,rfl⟩
  exact .inl (env.fail w (by simp at h'; omega) _ _)

theorem External.inverse (env : External key fs) (ha : Atom key boundary fs xs h a u n)
    (hn : 128 ≤ n) (hw : n+2 ≤ d) :
    Eval key boundary fs xs h (.call "scalar_inv" [a]) (fun vs _ => vs = [.unknown]) d := by
  refine Eval.cost (Eval.call (Args.exact (show 1 ≤ n by omega) (.cons ha .nil)) ?_) hw
  rintro w h' _ _ ⟨rfl,rfl⟩
  exact env.inv w (by simp at h'; omega) _ _

#assert_axioms Atom.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.staticcall [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.failure [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.inverse [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
