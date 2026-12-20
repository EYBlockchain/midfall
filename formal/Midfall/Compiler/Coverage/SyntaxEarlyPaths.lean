import Midfall.Compiler.Coverage.SyntaxExternal

/-! Track normal, early-returning and halting paths through the abstract interpreter. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Early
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

variable {cell : Cell} {after : Vars → Heap → Prop} {adv : Body}


def SafeReturn (cell : Cell) (r : Option Heap) : Prop :=
  ∀ k, r = some k → Saved cell k

def Paths (cell : Cell) (out : Result α) (post : α → Heap → Prop) : Prop :=
  ∃ (branch : Permissions.Flow α), out = some branch ∧ SafeReturn cell branch.returns ∧
    ∀ x h, branch.more = some (x,h) → post x h

theorem SafeReturn.none : SafeReturn cell none := by intro _ h; contradiction

theorem SafeReturn.join {a b : Option Heap} (ha : SafeReturn cell a) (hb : SafeReturn cell b) :
    SafeReturn cell (joinReturns a b) := by
  cases a with
  | none => exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      intro k he
      cases he
      exact (ha _ rfl).meet (hb _ rfl)

theorem Paths.success {x : α} {p : α → Heap → Prop} (hp : p x h) :
    Paths cell (done x h) p := by
  refine ⟨_,rfl,.none,?_⟩
  intro _ _ he
  cases he
  exact hp

theorem Paths.stop {p : α → Heap → Prop} : Paths cell stopped p :=
  ⟨_,rfl,.none,fun _ _ h => by contradiction⟩

theorem Paths.finishes {out : Result α} {p : α → Heap → Prop} (hr : Finishes out p) :
    Paths cell out p := by
  rcases hr with rfl|⟨_,_,rfl,hp⟩
  · exact .stop
  · exact .success hp

theorem Paths.bind {out : Result α} {p : α → Heap → Prop} {q : β → Heap → Prop}
    {f : α → Heap → Result β} (hr : Paths cell out p)
    (hf : ∀ x h, p x h → Paths cell (f x h) q) :
    Paths cell (next out f) q := by
  obtain ⟨⟨more,ret⟩,rfl,hs,hm⟩ := hr
  cases more with
  | none => exact ⟨_,rfl,hs,fun _ _ h => by contradiction⟩
  | some m =>
    obtain ⟨x,h⟩ := m
    obtain ⟨branch,he,hb,hp⟩ := hf x h (hm _ _ rfl)
    refine ⟨⟨branch.more,joinReturns ret branch.returns⟩,?_,hs.join hb,hp⟩
    simp [Permissions.next,he]

theorem Paths.weaken {out : Result α} {p q : α → Heap → Prop} (hr : Paths cell out p)
    (hf : ∀ x h, p x h → q x h) : Paths cell out q := by
  obtain ⟨a,he,hs,hm⟩ := hr
  exact ⟨a,he,hs,fun x h hk => hf x h (hm _ _ hk)⟩

theorem Paths.recover {out : Result Vars} (hr : Paths cell out (fun _ k => Saved cell k))
    (ns : Names) :
    Finishes (out.map (Permissions.recover ns)) (fun vs k =>
      vs.length = ns.length ∧ Saved cell k) := by
  obtain ⟨⟨more,ret⟩,rfl,hs,hm⟩ := hr
  cases more with
  | none =>
    cases ret with
    | none => exact .inl rfl
    | some k => exact .inr ⟨_,_,rfl,List.length_replicate,hs k rfl⟩
  | some m =>
    obtain ⟨xs,k⟩ := m
    cases ret with
    | none => exact .inr ⟨_,_,rfl,List.length_map _,hm _ _ rfl⟩
    | some t => exact .inr ⟨_,_,rfl,List.length_replicate,(hm _ _ rfl).meet (hs _ rfl)⟩

#assert_axioms SafeReturn.none [propext, Classical.choice, Quot.sound] native []
#assert_axioms SafeReturn.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Paths.success [propext, Classical.choice, Quot.sound] native []
#assert_axioms Paths.stop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Paths.finishes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Paths.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Paths.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Paths.recover [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Early
