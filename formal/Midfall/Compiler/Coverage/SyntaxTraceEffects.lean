import Midfall.Compiler.Coverage.SyntaxTraceArithmetic

/-! Bound every generated transcript operation by its allocated buffer and slot. -/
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


open Midfall.CheckedGenerator.Parser (Slot Effect)

def Permitted : Effect → Prop
  | .store d v => boundary ≤ d ∧ d+32 ≤ 2^256 ∧ Allowed v
  | .point d _ | .copy d _ => boundary ≤ d ∧ d+128 ≤ 2^256
  | .squeeze tm n d =>
    boundary ≤ tm ∧ tm+32 ≤ 2^256 ∧ tm+n ≤ 2^256 ∧ boundary ≤ d ∧ d+32 ≤ 2^256
  | .check _ => True

def AllowedEvents (cell : Cell) (es : List Effect) : Prop :=
  ∀ e ∈ es, Permitted e ∧ e.spares cell.pos cell.size

theorem events_append {xs ys : List Effect} :
    AllowedEvents cell (xs ++ ys) ↔ AllowedEvents cell xs ∧ AllowedEvents cell ys :=
  List.forall_mem_append

theorem allowed_slots {s : Slot}
    (hn : boundary + n ≤ 2^256) (hr : boundary + s.nextSize n ≤ 2^256)
    (hs : ∀ c ∈ Flow.owned s, boundary ≤ c.1 ∧ c.1+c.2 ≤ 2^256) :
    ∀ e ∈ s.effects boundary p n, Permitted e := by
  haveI : Nonempty Effect := ⟨.check []⟩
  cases s <;>
    simp only [Slot.effects,Slot.nextSize,Flow.owned,List.forall_mem_cons,List.not_mem_nil,
      false_implies,forall_const,and_true,true_and,Permitted,Allowed,Load,Range,boundary] at hn hr hs ⊢
  all_goals omega

theorem allowed_path {p' n' : Nat} {ss : List Slot}
    (hp : Flow.Path q p n p' n' ss) (ht : q ≤ 2^256) (hn : boundary + n ≤ q)
    (hs : ∀ c ∈ Flow.cells ss, boundary ≤ c.1 ∧ c.1+c.2 ≤ 2^256) :
    ∀ e ∈ Parser.script boundary p n ss, Permitted e := by
  induction hp with
  | nil => simp [Parser.script]
  | @cons p n p' n' s ss hr _ hp ih =>
    rw [Flow.cells_cons,List.forall_mem_append] at hs
    rw [Parser.script,List.forall_mem_append]
    exact ⟨allowed_slots (hn.trans ht) (hr.trans ht) hs.1,ih hr hs.2⟩

#assert_axioms events_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms allowed_slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms allowed_path [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
