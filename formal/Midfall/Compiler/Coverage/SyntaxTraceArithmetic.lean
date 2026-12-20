import Midfall.Compiler.Coverage.SyntaxTraceSlots

/-! The transcript language's arithmetic preserves every literal and exposes all memory reads. -/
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


def Match : Parser.Val → Value → Prop
  | .atom a, v => Fits a v
  | _,_ => True

def Allowed : Parser.Val → Prop
  | .read p | .masked p => Load boundary p
  | .atom _ => True

theorem literal {z : U256} (hl : value.literal = some z) :
    value = .atom (.lit z) := by
  unfold Parser.Val.literal at hl
  split at hl <;> cases hl
  rfl

theorem pair_allows {b c : Parser.Val} {op : Op} (hp : Parser.pair op b c = some value)
    (hv : Allowed value) : Allowed b ∧ Allowed c := by
  unfold Parser.pair at hp
  split at hp <;> repeat' first | split at hp | contradiction
  all_goals cases hp
  all_goals first | exact ⟨trivial,trivial⟩ | exact ⟨hv,trivial⟩

theorem pair_op {b c : Parser.Val} {op : Op}
    (hp : Parser.pair op b c = some value) (hu : Match b u) (hw : Match c w) :
    ∃ v, operate key boundary h op [u,w] = done [v] h ∧ Match value v := by
  unfold Parser.pair at hp
  split at hp
  · change u = .number _ at hu
    change w = .number _ at hw
    subst u w
    split at hp
    · rename_i he; subst op; cases hp; exact ⟨_,rfl,rfl⟩
    split at hp
    · rename_i he; subst op; cases hp; exact ⟨_,rfl,rfl⟩
    split at hp
    · rename_i he; subst op; cases hp; exact ⟨_,rfl,rfl⟩
    contradiction
  · split at hp <;> [skip; contradiction]
    rename_i he
    rw [he.1]
    cases hp
    obtain ⟨v,hv⟩ := Access.pair_op (key := key) (lim := boundary) (h := h) (op := .lt) rfl u w
    exact ⟨v,hv,trivial⟩
  · split at hp <;> [skip; contradiction]
    rename_i he
    rw [he]
    cases hp
    obtain ⟨v,hv⟩ := Access.pair_op (key := key) (lim := boundary) (h := h) (op := .and) rfl u w
    exact ⟨v,hv,trivial⟩
  · split at hp <;> [skip; contradiction]
    rename_i he
    rw [he.1]
    cases hp
    obtain ⟨v,hv⟩ := Access.pair_op (key := key) (lim := boundary) (h := h) (op := .and) rfl u w
    exact ⟨v,hv,trivial⟩
  · contradiction

#assert_axioms literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_allows [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_op [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
