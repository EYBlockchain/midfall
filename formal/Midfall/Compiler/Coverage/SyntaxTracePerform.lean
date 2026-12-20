import Midfall.Compiler.Coverage.SyntaxTraceRhs

/-! Transfer the translator's word stores and calldata copies. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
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

open Midfall.Assumptions (r)
open Midfall.LoweringV3.TranscriptRows
open Vm.Execution (Code)
variable {σ τ ρ : Parser.Vars} {atom atom' : Parser.Atom} {value : Parser.Val}
  {tm fuel : Nat} {cell : Cell} {env : Funs} {code : Code}
  {res : Parser.Result} {events : List Parser.Effect} {es : List E}

variable {buf src dst : U256} {parent : Funs}


theorem perform {op : Op} (hs : Locals m σ xs) (hh : Saved cell h)
    (he : Parser.perform σ n op es = some res)
    (ha : AllowedEvents cell res.effects) :
    Exec key boundary fs xs h (.exprStmt (.builtin op es)) (Finish cell m res.vars) (4*n+161) := by
  obtain ⟨vs,hargs,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨ef,hact,ht⟩ := Option.bind_eq_some_iff.mp hr
  cases ht
  change AllowedEvents cell [ef] at ha
  obtain ⟨hp,haway⟩ := ha _ List.mem_cons_self
  unfold Parser.action at hact
  split at hact
  · split at hact <;> [skip; contradiction]
    rename_i ho
    subst op
    cases hact
    obtain ⟨a,t,rfl,h₁,ht⟩ := args_cons hargs
    obtain ⟨e,l,rfl,h₂,hl⟩ := args_cons ht
    cases args_nil hl
    obtain ⟨hlo,hup,hv⟩ := hp
    obtain ⟨v,hv,_⟩ := transfer (key := key) (fs := fs) (h := h) hs.agree h₂ hv
    apply Exec.effect (Eval.store (number hs.agree h₁) hv (by omega)
      (.inr (.inr ⟨hlo,hup⟩)) (by omega))
    rintro _ _ ⟨_,rfl⟩
    exact ⟨hs,hh.store haway _⟩
  · split at hact <;> [skip; contradiction]
    rename_i ho
    obtain ⟨rfl,rfl⟩ := ho
    cases hact
    obtain ⟨a,t,rfl,h₁,ht⟩ := args_cons hargs
    obtain ⟨e,l,rfl,h₂,hl⟩ := args_cons ht
    obtain ⟨c,k,rfl,h₃,hk⟩ := args_cons hl
    cases args_nil hk
    obtain ⟨hlo,hup⟩ := hp
    apply Exec.effect (Eval.callData (number hs.agree h₁) (number hs.agree h₂)
      (number hs.agree h₃) (by omega) (.inr (.inr ⟨hlo,hup⟩)) (by omega))
    rintro _ _ ⟨_,rfl⟩
    exact ⟨hs,hh.forget haway⟩
  · contradiction

#assert_axioms perform [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
