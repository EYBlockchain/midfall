import Midfall.Compiler.Coverage.SyntaxStore
import Midfall.Compiler.Coverage.SyntaxFail

/-! A memory range supporting writes, copies and precompile responses under an invariant. -/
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


variable {P : Heap → Prop} {cell : Cell}

theorem Exec.rejectWith
    (he : Eval key lim fs xs h e (fun vs k => Single vs k ∧ P k) n)
    (hb : ∀ k, P k → Exec key lim fs xs k (.block b) Stops n) :
    Exec key lim fs xs h (.cond e b) (fun ys k => ys = xs ∧ P k) (n+1) := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    have hd := Nat.le_of_succ_le_succ hm
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (he m hd).bind
    rintro _ k ⟨⟨v,rfl⟩,hp⟩
    dsimp only [onTrue]
    rw [(hb k hp m hd).stops]
    cases Permissions.test v with
    | none => exact .inr ⟨xs,k,rfl,rfl,hp⟩
    | some v => cases v <;> first | exact .inl rfl | exact .inr ⟨xs,k,rfl,rfl,hp⟩

structure Frame (P : Heap → Prop) (p n : Nat) : Prop where
  low : boundary ≤ p
  high : p+n ≤ 2^256
  store : ∀ {i}, p ≤ i → i+32 ≤ p+n → ∀ {h}, P h → ∀ v, P (Permissions.store h i v)
  forget : ∀ {i j}, p ≤ i → i+j ≤ p+n → ∀ {h}, P h → P (Permissions.forget h i j)

theorem Frame.saved (hp : boundary ≤ p) (hu : p+n ≤ 2^256) (ha : Away cell p n) :
    Frame (Saved cell) p n :=
  ⟨hp,hu,fun {_} hl hh {_} hs v => hs.store (ha.sub hl hh) v,
    fun {_ _} hl hh {_} hs => hs.forget (ha.sub hl hh)⟩

theorem Frame.any (hp : boundary ≤ p) (hu : p+n ≤ 2^256) :
    Frame (fun _ => True) p n :=
  ⟨hp,hu,fun {_} _ _ {_} _ _ => trivial,fun {_ _} _ _ {_} _ => trivial⟩

theorem Frame.sub (hf : Frame P p n) (hl : p ≤ i) (hu : i+j ≤ p+n) :
    Frame P i j :=
  ⟨hf.low.trans hl,hu.trans hf.high,
    fun {_} hx hy => hf.store (hl.trans hx) (hy.trans hu),
    fun {_ _} hx hy => hf.forget (hl.trans hx) (hy.trans hu)⟩

#assert_axioms Exec.rejectWith [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.saved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.any [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.sub [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
