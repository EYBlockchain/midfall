import Midfall.Compiler.Coverage.SyntaxBudget
import Midfall.Compiler.Permissions.Check

/-! Compositional acceptance criteria for the memory analyzer. Halts have no continuation. -/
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

/-- Normal execution or a terminating branch, excluding analysis failure. -/
def Finishes (out : Result α) (post : α → Heap → Prop) : Prop :=
  out = stopped ∨ ∃ v h, out = done v h ∧ post v h

theorem Finishes.ok {out : Result α} {post : α → Heap → Prop}
    (h : Finishes out post) : out.isSome = true := by
  rcases h with rfl | ⟨_,_,rfl,_⟩ <;> rfl

theorem Finishes.weaken {out : Result α} {post post' : α → Heap → Prop}
    (h : Finishes out post) (k : ∀ v m, post v m → post' v m) : Finishes out post' := by
  rcases h with h | ⟨v,m,r,w⟩
  · exact Or.inl h
  · exact Or.inr ⟨v,m,r,k v m w⟩

theorem next_done (v : α) (h : Heap) (f : α → Heap → Result β) :
    next (done v h) f = f v h := by
  cases hy : f v h <;> simp only [next,done,hy,Option.bind_eq_bind,Option.bind_some]
  all_goals rfl

theorem next_stop (f : α → Heap → Result β) : next stopped f = stopped := rfl

theorem Finishes.next {out : Result α} {post : α → Heap → Prop} {post' : β → Heap → Prop}
    {f : α → Heap → Result β} (h : Finishes out post)
    (k : ∀ v m, post v m → Finishes (Permissions.next (done v m) f) post') :
    Finishes (Permissions.next out f) post' := by
  rcases h with rfl | ⟨v,m,rfl,w⟩
  · exact .inl rfl
  · exact k v m w

theorem Finishes.bind {out : Result α} {post : α → Heap → Prop} {post' : β → Heap → Prop}
    {f : α → Heap → Result β} (h : Finishes out post)
    (k : ∀ v m, post v m → Finishes (f v m) post') :
    Finishes (Permissions.next out f) post' := by
  apply h.next
  intro v m hv
  rw [next_done]
  exact k v m hv

def keys (xs : Vars) : Names := xs.map Prod.fst

def Same (xs ys : Vars) (_ : Heap) : Prop := keys ys = keys xs

def Runs (key : Option (List UInt8)) (lim : Nat) (fs : Funs)
    (xs : Vars) (h : Heap) (b : Body) (post : Vars → Heap → Prop) (cost : Nat) :=
  ∀ n, cost ≤ n → Finishes ((engine key lim n).stmts fs xs h b) post

/-- The PCS only calls these two helpers. Their proof applies for every
argument and abstract heap, with a budget independent of program size. -/
structure External (key : Option (List UInt8)) (fs : Funs) : Prop where
  fail : ∀ n, 128 ≤ n → ∀ v h,
    applyFun (engine key boundary n) fs "fail" [v] h = stopped
  inv : ∀ n, 128 ≤ n → ∀ v h,
    Finishes (applyFun (engine key boundary n) fs "scalar_inv" [v] h)
      (fun vs _ => vs = [.unknown])

theorem External.push (h : External key fs) : External key ([]::fs) := by
  constructor
  · intro n hn v k
    exact h.fail n hn v k
  · intro n hn v k
    exact h.inv n hn v k

theorem External.block (h : External key fs) (empty : YulSemantics.hoist evm b = []) :
    External key (YulSemantics.hoist evm b :: fs) := by rw [empty]; exact h.push

/-- Obligation on one closed PCS sub-block. Local bindings are scoped
to the block. No memory contents are assumed or required on exit. -/
def Pcs (b : Body) : Prop :=
  ∀ {key fs xs}, External key fs → "success" ∈ keys xs → "r" ∈ keys xs →
    ∀ h n, 34000 + count 62 b ≤ n →
      Finishes ((engine key boundary n).stmt fs xs h (.block b)) (Same xs)

#assert_axioms next_done [propext, Quot.sound] native []
#assert_axioms Finishes.bind [propext, Quot.sound] native []
#assert_axioms External.push [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
