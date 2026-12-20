import Midfall.Compiler.Coverage.Vm.Store
import Midfall.Compiler.Coverage.Vm.LiteralChecks

/-! Direct execution starts with the exact power table, main accumulator and array of symbolic opening cells. These properties are invariant under main-only writes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}
open Direct.Structured (fields start power current sumTerms expected)
open Direct (Layout Build)
open Writes (Image Good)
variable {l : Vm.Plan} {u' : Build} {L : Layout} {ts : List Vm.Term}


def literal (L : Layout) (B : Bindings) : Context := ⟨false,fields L B,[]⟩

structure Path (L : Layout) (B : Bindings) : Prop where
  aligned : L.state % 32 = 0
  bound : L.power L.count ≤ 2^256
  inputs : ∀ p ∈ B.addresses, p % 32 = 0 ∧ p+32 ≤ L.state

structure Partial (L : Layout) (B : Bindings) (xs : Cells) : Prop where
  inputs : Inputs (literal L B) xs B
  powers : ∀ k < L.count, At (literal L B) xs (L.power k) (form (power k))
  history : ∀ x ∈ xs, x.1 = L.state

namespace Path

theorem of_image (h : Image l B u') : Path u'.layout B := by
  refine ⟨h.state.symm ▸ h.mem.accumulator,h.powers.trans
    ((Nat.le_add_right _ _).trans h.bound),?_⟩
  intro p hp
  have e := h.mem.input _ hp
  rw [h.state]
  exact ⟨e.2.2.2.2,e.2.1.trans h.mem.top.2.2.1⟩

theorem power_aligned (h : Path L B) (k : Nat) : L.power k % 32 = 0 := by
  have := h.aligned
  unfold Layout.power
  omega

theorem power_mem (L : Layout) (B : Bindings) (hk : k < L.count) :
    (fields L B).lookup (L.power k) = some (power k) := by
  have h : Function.Injective L.power := by
    intro i j he
    unfold Layout.power at he
    omega
  rw [fields,List.lookup_cons,beq_eq_false_iff_ne.mpr
    (show L.power k ≠ L.state by unfold Layout.power; omega)]
  simp only [List.lookup_append,lookup_map power h (List.mem_range.mpr hk)]
  rfl

theorem query (h : Path L B) (hp : p ∈ B.addresses) :
    (fields L B).lookup p = some (Direct.Structured.load p) := by
  have he := (h.inputs _ hp).2
  have hs : (((List.range L.count).map fun k => (L.power k,power k)) : Cells).lookup p = none := by
    apply List.lookup_eq_none_iff.mpr
    intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp only [bne_iff_ne,Layout.power]
    omega
  rw [fields,List.lookup_cons,beq_eq_false_iff_ne.mpr (show p ≠ L.state by omega)]
  simp only [List.lookup_append,hs,lookup_input hp]
  rfl

theorem initial (h : Path L B) : Partial L B [] := by
  refine ⟨?_,?_,by simp⟩
  · exact fun p hp => At.initial (h.inputs _ hp).1 rfl (h.query hp)
  · exact fun k hk => At.initial (h.power_aligned k) rfl (power_mem L B hk)

theorem push (h : Path L B) (hi : Partial L B xs) (X : Vm.Term) :
    Partial L B ((L.state,X) :: xs) := by
  refine ⟨hi.inputs.frame (fun _ hp => (h.inputs _ hp).1) ?_ X,?_,?_⟩
  · intro e
    have := (h.inputs _ e).2
    omega
  · exact fun k hk => (hi.powers _ hk).frame (h.power_aligned k)
      (by unfold Layout.power; omega) X
  · exact List.forall_mem_cons.mpr ⟨rfl,hi.history⟩

theorem current_at (h : Path L B) (xs : Cells) :
    At (literal L B) xs L.state (form (current L xs)) := by
  unfold current
  cases he : xs.lookup L.state with
  | some X => exact At.get he rfl
  | none =>
    refine ⟨.field start,?_,Represents.field _⟩
    simp only [literal,Vm.Execution.read,he,h.aligned,true_or,ite_true]
    simp [fields]

end Path

#assert_axioms Path.of_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.power_aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.power_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.current_at [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

