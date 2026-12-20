import Midfall.Compiler.Coverage.SyntaxTraceInvoke

/-! Transfer the translator's pure expressions, helper calls, declarations and assignments. -/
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


def Finish (cell : Cell) (m : Nat) (σ : Parser.Vars) (xs : Vars) (h : Heap) : Prop :=
  Locals m σ xs ∧ Saved cell h

theorem plain (hs : Agrees σ xs) (hh : Saved cell h)
    (he : Parser.plainArg σ n e = some (atom,events)) :
    Eval key boundary fs xs h e (Ret cell atom) (4*n+160) := by
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp hr
  cases ht
  have heq : v = .atom atom := by unfold Parser.Val.local? at hu; split at hu <;> cases hu; rfl
  subst v
  obtain ⟨w,hw,hm⟩ := transfer (key := key) (fs := fs) (h := h) hs hv trivial
  exact Eval.weaken hw (fun _ _ ⟨hv,hk⟩ => ⟨⟨w,hv,hm⟩,hk.symm ▸ hh⟩) (by omega)

theorem rhs (hb : Book key fs parent) (hs : Agrees σ xs) (hh : Saved cell h)
    (he : Parser.rhs boundary σ n e = some (atom,events))
    (ha : AllowedEvents cell events) :
    Eval key boundary fs xs h e (Ret cell atom) (4*n+160) := by
  cases e with
  | call =>
    rw [Parser.rhs] at he
    obtain ⟨_,hargs,hop⟩ := Option.bind_eq_some_iff.mp he
    exact invoke hb hs hh hargs hop ha
  | _ => exact plain hs hh he

theorem declare (hb : Book key fs parent) (hs : Locals m σ xs) (hh : Saved cell h)
    (he : Parser.declare boundary σ n x e = some res)
    (ha : AllowedEvents cell res.effects) :
    Exec key boundary fs xs h (.letDecl [x] (some e)) (Finish cell m res.vars) (4*n+161) := by
  obtain ⟨⟨a,es⟩,hv,hr⟩ := Option.bind_eq_some_iff.mp he
  cases hr
  apply Exec.init (rhs hb hs.agree hh hv ha)
  rintro _ _ ⟨⟨v,rfl,hv⟩,hk⟩
  exact ⟨.push hv hs,hk⟩

theorem assign (hb : Book key fs parent) (hs : Locals m σ xs) (hh : Saved cell h)
    (he : Parser.assign boundary σ n x e = some res)
    (ha : AllowedEvents cell res.effects) :
    Exec key boundary fs xs h (.assign [x] e) (Finish cell m res.vars) (4*n+161) := by
  obtain ⟨⟨a,es⟩,hv,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨τ,ht,hr'⟩ := Option.bind_eq_some_iff.mp hr
  cases hr'
  apply Exec.assign (rhs hb hs.agree hh hv ha)
  rintro _ _ ⟨⟨v,rfl,hv⟩,hk⟩
  exact ⟨hs.set hv ht,hk⟩

#assert_axioms plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms rhs [propext, Classical.choice, Quot.sound] native []
#assert_axioms declare [propext, Classical.choice, Quot.sound] native []
#assert_axioms assign [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
