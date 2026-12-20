import Midfall.Compiler.Coverage.SyntaxPureCheck

/-! Track exact abstract heaps through stores and static-call outputs. -/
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


variable {cell : Cell}

theorem Away.sub (ha : Away cell p n) (hl : p ≤ i) (hu : i + j ≤ p + n) :
    Away cell i j := by unfold Away at *; omega

theorem read_after_call (key : Option (List UInt8)) (h : Heap) (p : Nat) :
    read key (forget h p 32) p = .unknown := by
  have he : (forget h p 32).find? (fun c => decide (c.Covers p)) = none := by
    apply List.find?_eq_none.mpr
    intro c hc
    have hh := of_decide_eq_true (List.mem_filter.mp hc).2
    simp only [Cell.Covers,decide_eq_true_eq]
    omega
  rw [Permissions.read,he]

theorem Exec.store (ha : Atom key boundary fs xs h a (.number (word p)) n)
    (hc : Atom key boundary fs xs h c v n)
    (hp : boundary ≤ p) (hu : p + 32 ≤ 2^256) (hn : 1 ≤ n) (hd : n+3 ≤ d) :
    Exec key boundary fs xs h (.exprStmt (.builtin .mstore [a,c]))
      (Exact xs (Permissions.store h p v)) (d+1) := by
  apply Exec.effect (Eval.store ha hc hn (word_address hp hu) hd)
  rintro _ _ ⟨_,rfl⟩
  rw [word_nat (show p < 2^256 by omega)]
  exact ⟨rfl,rfl⟩

theorem Exec.thenStore (ha : Atom key boundary fs xs h a (.number (word p)) n)
    (hc : Free key boundary fs xs h c n)
    (hp : boundary ≤ p) (hu : p + 32 ≤ 2^256) (hn : 1 ≤ n) (hd : n+3 ≤ d)
    (hb : ∀ v, Runs key boundary fs xs (Permissions.store h p v) b post (d+1)) :
    Runs key boundary fs xs h (.exprStmt (.builtin .mstore [a,c]) :: b) post (d+2) := by
  obtain ⟨_,hv⟩ := hc
  exact Exec.thenExact (Exec.store ha hv hp hu hn hd) (hb _)

theorem Eval.oneWith {op : Op} {P : Heap → Prop} (ho : OneOp op = true)
    (he : Eval key lim fs xs h e (fun vs k => Single vs k ∧ P k) n) (hn : 1 ≤ n) :
    Eval key lim fs xs h (.builtin op [e]) (fun vs k => Single vs k ∧ P k) (n+2) := by
  have hh : Args key lim fs xs h [e] (fun vs k => Single vs k ∧ P k) (n+1) := by
    apply Args.cons (Args.nil (p := fun es k => es = [] ∧ k = h) ⟨rfl,rfl⟩ hn)
    rintro _ _ ⟨rfl,rfl⟩
    apply he.weaken _ le_rfl
    rintro _ _ ⟨⟨v,rfl⟩,hp⟩
    exact ⟨v,rfl,⟨v,rfl⟩,hp⟩
  apply Eval.builtin hh
  rintro _ m ⟨⟨v,rfl⟩,hp⟩
  obtain ⟨u,hv⟩ := single_op (key := key) (lim := lim) (h := m) ho v
  exact .inr ⟨_,_,hv,⟨u,rfl⟩,hp⟩

#assert_axioms Away.sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_after_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.thenStore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.oneWith [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
