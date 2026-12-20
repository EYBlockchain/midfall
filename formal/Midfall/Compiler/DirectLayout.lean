import Midfall.Compiler.Pool
import Midfall.Generator.PlanNew

/-! Address binding for the Direct back end. This resolver is independent
of the VM's token translation. As in quotient_direct.rs, non-committed
instances are resolved only at rotation zero. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

def wordAddress (w : Word) : Option Nat :=
  match w.loc, w.ptr.value with
  | .memory, .integer n => if 0 ≤ n then some n.toNat else none
  | _, _ => none

structure Layout where
  frame : Vm.Frame
  instancePtr : Nat
  selector : Nat
  state : Nat
  stack : Nat
  stackWords : Nat
  constBase : Nat
  count : Nat
  columns : List Nat

def Layout.resolve (l : Layout) : Slot → Option Nat
  | .advice i k => (hashMapGet l.frame.data.adviceEvals (i, k)).bind wordAddress
  | .fixed i k => (hashMapGet l.frame.data.fixedEvals (i, k)).bind wordAddress
  | .instanceCol i k =>
      if i < l.frame.meta_.numCommittedInstances then
        (hashMapGet l.frame.data.committedInstanceEvals (i, k)).bind wordAddress
      else if k = 0 then some l.instancePtr else none
  | .challenge i => l.frame.data.challenges[i]?.bind wordAddress

def Layout.ptr (l : Layout) (s : Slot) : Nat := (l.resolve s).getD 0
def Layout.prime (l : Layout) := l.state + 32
def Layout.power (l : Layout) (k : Nat) := l.state + 64 + 32 * k
def Layout.constPtr (l : Layout) (i : Nat) := l.constBase + 32 * i
def Layout.bucket (l : Layout) : Option Nat → Nat
  | none => l.state
  | some c => l.selector + 32 * l.columns.idxOf c

def Layout.free (l : Layout) (p : Nat) : Prop :=
  p % 32 = 0 ∧ p + 32 ≤ 2^256 ∧
  (p + 32 ≤ l.selector ∨ l.selector + 32 * l.columns.length ≤ p) ∧
  (p + 32 ≤ l.state ∨ l.power l.count ≤ p) ∧
  (p + 32 ≤ l.stack ∨ l.stack + 32 * l.stackWords ≤ p)

instance (l : Layout) (p : Nat) : Decidable (l.free p) := by
  unfold Layout.free; infer_instance

def Layout.check (l : Layout) (gs : Gates) : Bool :=
  ((gs.flatMap fun g => Vm.slots g.2).all fun s =>
    (l.resolve s).isSome && decide (l.free (l.ptr s))) &&
  (List.range (pool gs).length).all fun i => decide (l.free (l.constPtr i))

theorem slot_bound {l : Layout} {gs : Gates} (h : l.check gs = true)
    {g : Identity FrR} (hg : g ∈ gs) {s : Slot} (hs : s ∈ Vm.slots g.2) :
    l.resolve s = some (l.ptr s) ∧ l.free (l.ptr s) := by
  have hslot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 s
    (List.mem_flatMap.mpr ⟨g, hg, hs⟩)
  obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.mp hslot
  refine ⟨?_, of_decide_eq_true hf⟩
  unfold Layout.ptr
  cases he : l.resolve s <;> simp_all

theorem pool_bound {l : Layout} {gs : Gates} (h : l.check gs = true)
    {x : FrR} (hx : x ∈ pool gs) : l.free (l.constPtr ((pool gs).idxOf x)) :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _
    (List.mem_range.mpr (List.idxOf_lt_length_of_mem hx)))

theorem rotated_uncommitted (l : Layout) {i : Nat} {k : Int}
    (hu : l.frame.meta_.numCommittedInstances ≤ i) (hk : k ≠ 0) :
    l.resolve (.instanceCol i k) = none := by
  simp [Layout.resolve, Nat.not_lt_of_ge hu, hk]

#assert_axioms slot_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms pool_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms rotated_uncommitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
