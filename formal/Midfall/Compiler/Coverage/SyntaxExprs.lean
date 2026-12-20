import Midfall.Compiler.Coverage.SyntaxVariables

/-! Right-to-left evaluation and argument summaries for verified memory checks. -/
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

variable {p q : Values → Heap → Prop} {es : List E} {op : Op}

def Eval (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (e : E) (p : Values → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Finishes ((engine key lim n).expr fs xs h e) p

def Args (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (es : List E) (p : Values → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Finishes ((engine key lim n).args fs xs h es) p

def Atom (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (e : E) (v : Value) (d : Nat) :=
  Eval key lim fs xs h e (fun vs k => vs = [v] ∧ k = h) d

theorem Eval.weaken (he : Eval key lim fs xs h e p d)
    (hw : ∀ ys k, p ys k → q ys k) (hc : d ≤ n) : Eval key lim fs xs h e q n :=
  fun _ hk => (he _ (hc.trans hk)).weaken hw

theorem Eval.cost (he : Eval key lim fs xs h e p d)
    (hc : d ≤ n) : Eval key lim fs xs h e p n := he.weaken (fun _ _ h => h) hc

theorem Atom.cost (he : Atom key lim fs xs h e v d)
    (hc : d ≤ n) : Atom key lim fs xs h e v n := Eval.cost he hc

theorem Atom.lit (v : YulSemantics.Literal) (hn : 1 ≤ n) :
    Atom key lim fs xs h (.lit v) (.number (evm.litValue v)) n := by
  intro m hm
  cases m with
  | zero => omega
  | succ => exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem Atom.num (v : Nat) (hn : 1 ≤ n) :
    Atom key lim fs xs h (.lit (.number v)) (.number (BitVec.ofNat 256 v)) n :=
  Atom.lit _ hn

theorem Atom.var (hv : Permissions.get xs x = some v) (hn : 1 ≤ n) :
    Atom key lim fs xs h (.var x) v n := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    rw [stage_succ]
    simp only [stage,evalExpr,hv]
    exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem Args.nil (hp : p [] h) (hn : 1 ≤ n) : Args key lim fs xs h [] p n := by
  intro m hm
  cases m with
  | zero => omega
  | succ => exact .inr ⟨_,_,rfl,hp⟩

theorem Args.cons (ht : Args key lim fs xs h es q n)
    (he : ∀ ws k, q ws k →
      Eval key lim fs xs k e (fun vs m => ∃ v, vs = [v] ∧ p (v :: ws) m) n) :
    Args key lim fs xs h (e :: es) p (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalArgs]
    apply (ht w (by omega)).bind
    intro ws k hq
    apply (he ws k hq w (by omega)).bind
    rintro _ m ⟨v,rfl,hp⟩
    exact .inr ⟨_,_,rfl,hp⟩

theorem Args.exact (hn : 1 ≤ n) (he : List.Forall₂ (fun e v => Atom key lim fs xs h e v n) es vs) :
    Args key lim fs xs h es (fun ws k => ws = vs ∧ k = h) (n+es.length) := by
  induction he with
  | nil => exact Args.nil ⟨rfl,rfl⟩ hn
  | cons hv _ ih =>
    rw [List.length_cons,← Nat.add_assoc]
    apply Args.cons ih
    rintro _ _ ⟨rfl,rfl⟩
    refine Eval.weaken hv ?_ (Nat.le_add_right ..)
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨_,rfl,rfl,rfl⟩

theorem Eval.builtin (ha : Args key lim fs xs h es q n)
    (hop : ∀ vs k, q vs k → Finishes (operate key lim k op vs) p) :
    Eval key lim fs xs h (.builtin op es) p (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalExpr]
    exact (ha w (by omega)).bind hop

theorem Eval.call (ha : Args key lim fs xs h es q n)
    (hf : ∀ w, n ≤ w → ∀ vs k, q vs k → Finishes (applyFun (engine key lim w) fs x vs k) p) :
    Eval key lim fs xs h (.call x es) p (n+1) := by
  intro w hw
  cases w with
  | zero => omega
  | succ w =>
    rw [stage_succ]
    simp only [stage,evalExpr]
    exact (ha w (by omega)).bind (hf w (by omega))

theorem Atom.builtin (hn : 1 ≤ n)
    (he : List.Forall₂ (fun e v => Atom key lim fs xs h e v n) es vs)
    (hop : operate key lim h op vs = done [v] h) (hw : n + es.length + 1 ≤ d) :
    Atom key lim fs xs h (.builtin op es) v d := by
  refine Eval.cost (Eval.builtin (Args.exact hn he) ?_) hw
  rintro _ _ ⟨rfl,rfl⟩
  exact .inr ⟨_,_,hop,rfl,rfl⟩

#assert_axioms Atom.lit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.var [propext, Classical.choice, Quot.sound] native []
#assert_axioms Args.exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Atom.builtin [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
