import Midfall.Compiler.Coverage.SyntaxTraceGate
import Midfall.Compiler.Coverage.SyntaxTracePerform

/-! Per-step simulation of transcript scopes and loop entry. -/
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


open YulSemantics (hoist)
variable {pre advance : Body}

def Action (key : Option (List UInt8)) (fs : Funs) (xs : Vars) (h : Heap)
    (post : Vars → Heap → Prop) (n : Nat) : Code → Prop
  | .stmt s => Exec key boundary fs xs h s post n
  | .stmts b => Runs key boundary fs xs h b post n
  | .loop e p b => Iter key boundary fs xs h e p b post n
  | _ => False

def budget (n : Nat) := 4*n+192

def Sound (n : Nat) : Prop :=
  ∀ {key fs parent m σ xs cell h res code},
    Book key fs parent → Locals m σ xs → Saved cell h →
    Parser.execute boundary n σ code = some res → AllowedEvents cell res.effects →
    Action key fs xs h (Finish cell m res.vars) (budget n) code

theorem hoist_none (hl : Opening.localOnly b = true) : hoist evm b = [] := by
  induction b with
  | nil => rfl
  | cons a rest ih =>
    simp only [Opening.localOnly,List.all_cons,Bool.and_eq_true] at hl
    have tail := ih hl.2
    unfold hoist at tail ⊢
    rw [List.filterMap_cons]
    cases a <;> first | exact tail | cases hl.1

theorem block (ih : Sound n) (hb : Book key fs parent) (hs : Locals m σ xs)
    (hh : Saved cell h) (he : Parser.block (Parser.execute boundary n) σ b = some res)
    (ha : AllowedEvents cell res.effects) :
    Exec key boundary fs xs h (.block b) (Finish cell m res.vars) (budget n+1) := by
  unfold Parser.block at he
  split at he <;> [skip; contradiction]
  rename_i hlocal
  obtain ⟨a,hr,rfl⟩ := Option.map_eq_some_iff.mp he
  have hbook : Book key (hoist evm b::fs) parent := by rw [hoist_none hlocal]; exact hb.push
  apply Exec.block (after := Finish cell m a.vars) (ih hbook hs hh hr ha)
  exact fun _ _ h' => ⟨hs.pop h'.1,h'.2⟩

theorem start (ih : Sound n) (hb : Book key fs parent) (hs : Locals m σ xs)
    (hh : Saved cell h) (he : Parser.start (Parser.execute boundary n) σ pre e advance b = some res)
    (ha : AllowedEvents cell res.effects) :
    Exec key boundary fs xs h (.forLoop pre e advance b) (Finish cell m res.vars) (budget n+1) := by
  unfold Parser.start at he
  split at he <;> [skip; contradiction]
  rename_i hlocal
  obtain ⟨a,h₁,hr⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨c,h₂,ht⟩ := Option.bind_eq_some_iff.mp hr
  cases ht
  have hbook : Book key (hoist evm pre::fs) parent := by rw [hoist_none hlocal]; exact hb.push
  obtain ⟨ha,hc⟩ := (events_append (xs := a.effects) (ys := c.effects)).mp ha
  apply Exec.loop (after := Finish cell m a.vars) (localPost := Finish cell m c.vars)
    (ih hbook hs hh h₁ ha)
  · exact fun _ _ h' => ih hbook h'.1 h'.2 h₂ hc
  · exact fun _ _ h' => ⟨hs.pop h'.1,h'.2⟩

#assert_axioms hoist_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms block [propext, Classical.choice, Quot.sound] native []
#assert_axioms start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
