import Midfall.Compiler.Coverage.SyntaxVariables

/-! Normal continuations keep the ambient names as a suffix, even across a scope restoration. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Syntax.Access

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys zs : Vars} {h k : Heap} {v : Value} {vs : Values}
  {e : E} {s : S} {b : Body} {post : Vars → Heap → Prop}
  {z : Result Vars} {a : Result α} {en : Engine}

/-- A continuing run may bind fresh locals only to the left of the current list. -/
def Suffix (xs : Vars) (out : Result Vars) : Prop :=
  ∀ ys k, out = done ys k → ∃ ns, keys ys = ns ++ keys xs

theorem done_next {f : α → Heap → Result Vars} (he : Permissions.next a f = done ys k) :
    ∃ x m, a = done x m ∧ f x m = done ys k := by
  have hh : Finishes (Permissions.next a f) (fun _ _ => True) := .inr ⟨_,_,he,trivial⟩
  rcases hh.inv with ha | ⟨x,m,ha,_⟩
  · simp [ha,Permissions.next,stopped,done] at he
  · rw [ha,next_done] at he
    exact ⟨x,m,ha,he⟩

theorem Suffix.same (he : keys ys = keys xs) :
    Suffix xs (done ys h) := by
  intro zs k hh
  cases hh
  exact ⟨[],he⟩

theorem Suffix.prefix (ys : Vars) : Suffix xs (done (ys ++ xs) h) := by
  intro zs k hh
  cases hh
  exact ⟨keys ys,keys_append ..⟩

theorem Suffix.no : Suffix xs none := by intro ys k hh; contradiction

theorem Suffix.follow {f : α → Heap → Result Vars}
    (hf : ∀ x m, Suffix xs (f x m)) :
    Suffix xs (Permissions.next a f) := by
  intro zs k he
  obtain ⟨x,m,_,hz⟩ := done_next he
  exact hf x m zs k hz

theorem Suffix.chain {f : Vars → Heap → Result Vars} (hz : Suffix xs z)
    (hf : ∀ ys m, Suffix ys (f ys m)) :
    Suffix xs (Permissions.next z f) := by
  intro zs k he
  obtain ⟨ys,m,hy,hz'⟩ := done_next he
  obtain ⟨us,hu⟩ := hz ys m hy
  obtain ⟨vs,hv⟩ := hf ys m zs k hz'
  exact ⟨vs ++ us,by rw [hv,hu,List.append_assoc]⟩

theorem Suffix.restored (hz : Suffix xs z) : Suffix xs (trim xs z) := by
  intro zs k he
  obtain ⟨ys,m,hy,hz'⟩ := done_next he
  obtain ⟨us,hu⟩ := hz ys m hy
  exact Suffix.same (keys_restore hu) zs k hz'

#assert_axioms done_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.no [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.follow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.restored [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Access
