import Midfall.Compiler.Coverage.Flow.AccessSuffixEngine

/-! Preservation of all previously bound names on normal returns of the memory checker. -/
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

theorem Runs.suffix (ha : Runs key lim fs xs h b post d) :
    Runs key lim fs xs h b (fun ys k => post ys k ∧ ∃ ns, keys ys = ns ++ keys xs) d := by
  intro n hn
  rcases ha n hn with hs | ⟨ys,k,he,hp⟩
  · exact .inl hs
  · exact .inr ⟨ys,k,he,hp,(suffix_engine key lim n).stmts fs xs h b ys k he⟩

theorem Runs.preserves (ha : Runs key lim fs xs h b post d) :
    Runs key lim fs xs h b (fun ys k => post ys k ∧ ∀ x ∈ keys xs, x ∈ keys ys) d := by
  apply ha.suffix.weaken _ le_rfl
  rintro ys k ⟨hp,ns,he⟩
  refine ⟨hp,?_⟩
  rw [he]
  exact fun _ hx => List.mem_append_right _ hx

#assert_axioms Runs.suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Runs.preserves [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Access
