import Midfall.Compiler.Coverage.SyntaxTracePoint
import Midfall.Compiler.Coverage.SyntaxTraceSqueeze

/-! Transfer the complete transcript helper dispatch and its heap effects. -/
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


theorem number (hs : Agrees σ xs) (he : Parser.eval σ n e = some (.atom (.lit buf))) :
    Atom key boundary fs xs h e (.number buf) (4*n+2) := by
  obtain ⟨v,hv,hm⟩ := transfer (key := key) (fs := fs) (h := h) hs he trivial
  change v = .number buf at hm
  exact hm ▸ hv

theorem call_two (ha : Atom key boundary fs xs h a u (4*n+2))
    (hc : Atom key boundary fs xs h c v (4*n+2))
    (hr : ∀ d, 128 ≤ d →
      Finishes (applyFun (engine key boundary d) fs x [u,v] h) ePost) :
    Eval key boundary fs xs h (.call x [a,c]) ePost (4*n+160) := by
  apply Eval.cost (d := 4*n+130+2+1) _ (by omega)
  apply Eval.call (Args.exact (n := 4*n+130) (by omega)
    (.cons (ha.cost (by omega)) (.cons (hc.cost (by omega)) .nil)))
  rintro d hd _ _ ⟨rfl,rfl⟩
  apply hr
  simp only [List.length_cons,List.length_nil] at hd
  omega

theorem invoke {values : List Parser.Val}
    (hb : Book key fs parent) (hs : Agrees σ xs) (hh : Saved cell h)
    (ha : Parser.args (Parser.eval σ n) es = some values)
    (hi : Parser.invoke boundary x values = some (atom,events))
    (he : AllowedEvents cell events) :
    Eval key boundary fs xs h (.call x es) (Ret cell atom) (4*n+160) := by
  unfold Parser.invoke at hi
  split at hi
  · cases args_nil ha
    split at hi <;> [skip; contradiction]
    rename_i hr
    subst x
    cases hi
    apply Eval.cost (d := 129) _ (by omega)
    apply Eval.call (Args.nil (p := fun vs k => vs = [] ∧ k = h) ⟨rfl,rfl⟩ (by decide))
    rintro d hd _ _ ⟨rfl,rfl⟩
    exact hb.init_run hh hd
  · obtain ⟨a,t,rfl,h₁,ht⟩ := args_cons ha
    obtain ⟨c,l,rfl,h₂,hl⟩ := args_cons ht
    cases args_nil hl
    split at hi
    · rename_i hr
      subst x
      cases hi
      obtain ⟨⟨hlo,hup,hv⟩,haway⟩ := he _ List.mem_cons_self
      obtain ⟨v,hv,_⟩ := transfer (key := key) (fs := fs) (h := h) hs h₂ hv
      exact call_two (number hs h₁) hv (fun _ hd => hb.common_run hh hd hlo hup haway)
    obtain ⟨p,hp,hnext⟩ := Option.bind_eq_some_iff.mp hi
    cases literal hp
    split at hnext
    · rename_i hr
      rw [hr.1]
      cases hnext
      obtain ⟨⟨hlo,hup⟩,haway⟩ := he _ List.mem_cons_self
      exact call_two (number hs h₁) (number hs h₂)
        (fun _ hd => hb.point_run hh hd hlo hup haway)
    split at hnext
    · rename_i hr
      subst x
      cases hnext
      obtain ⟨⟨_,_,hu,hlo,hup⟩,ha,hb'⟩ := he _ List.mem_cons_self
      exact call_two (number hs h₁) (number hs h₂)
        (fun _ hd => hb.squeeze_run hh hd hu hlo hup ha hb')
    contradiction
  · contradiction

#assert_axioms number [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
