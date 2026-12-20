import Midfall.Compiler.Coverage.SyntaxTraceEngine

/-! All successful translator steps simulate the memory checker at the derived budget. -/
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


variable {advance : Body}

theorem iterate_step (ih : Sound n) (hb : Book key fs parent) (hs : Locals m σ xs)
    (hh : Saved cell h)
    (he : Parser.iteration (Parser.execute boundary n) σ n e advance b = some res)
    (ha : AllowedEvents cell res.effects) :
    Iter key boundary fs xs h e advance b (Finish cell m res.vars) (budget n+1) := by
  obtain ⟨w,hw,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,hv,hl⟩ := Option.bind_eq_some_iff.mp hw
  cases literal hl
  have hn := (number (key := key) (fs := fs) (h := h) hs.agree hv).cost
    (n := budget n) (by unfold budget; omega)
  split at hr
  · rename_i hz
    subst w
    cases hr
    exact Iter.done hn ⟨hs,hh⟩
  rename_i hne
  obtain ⟨a,h₁,h'⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨c,h₂,h''⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨t,h₃,ht⟩ := Option.bind_eq_some_iff.mp h''
  cases ht
  change AllowedEvents cell (a.effects ++ (c.effects ++ t.effects)) at ha
  rw [events_append,events_append] at ha
  apply Iter.step (after := Finish cell m a.vars) (localPost := Finish cell m c.vars)
    hn hne (ih hb hs hh h₁ ha.1)
  · exact fun _ _ h' => ih hb h'.1 h'.2 h₂ ha.2.1
  · exact fun _ _ h' => ih hb h'.1 h'.2 h₃ ha.2.2

theorem one (ih : Sound n) (hb : Book key fs parent) (hs : Locals m σ xs)
    (hh : Saved cell h)
    (he : Parser.one boundary (Parser.execute boundary n) σ n s = some res)
    (ha : AllowedEvents cell res.effects) :
    Exec key boundary fs xs h s (Finish cell m res.vars) (budget n+1) := by
  unfold Parser.one at he
  split at he
  · exact block ih hb hs hh he ha
  · exact (declare hb hs hh he ha).cost (by unfold budget; omega)
  · exact (assign hb hs hh he ha).cost (by unfold budget; omega)
  · exact (perform hs hh he ha).cost (by unfold budget; omega)
  · exact (guard_run hb hs hh he).cost (by unfold budget; omega)
  · exact start ih hb hs hh he ha
  contradiction

theorem sound (n : Nat) : Sound n := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ he; cases he
  | succ n ih =>
    intro key fs parent m σ xs cell h res code hb hs hh he ha
    rw [Parser.execute] at he
    unfold Parser.step at he
    split at he
    · exact (one ih hb hs hh he ha).cost (by unfold budget; omega)
    · cases he
      exact (Runs.nil (post := Finish cell m σ) ⟨hs,hh⟩).cost (by unfold budget; omega)
    · obtain ⟨a,h₁,hr⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨t,h₂,ht⟩ := Option.bind_eq_some_iff.mp hr
      cases ht
      obtain ⟨ha,hc⟩ := (events_append (xs := a.effects) (ys := t.effects)).mp ha
      apply Runs.cost (m := budget n+1) _ (by unfold budget; omega)
      apply Exec.cons (post := Finish cell m a.vars) (ih hb hs hh h₁ ha)
      exact fun _ _ h' => ih hb h'.1 h'.2 h₂ hc
    · exact (iterate_step ih hb hs hh he ha).cost (by unfold budget; omega)
    · contradiction

#assert_axioms iterate_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms one [propext, Classical.choice, Quot.sound] native []
#assert_axioms sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
