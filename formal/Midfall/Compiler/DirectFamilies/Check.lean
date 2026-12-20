import Midfall.Compiler.DirectFamilies.Weight
import Midfall.Compiler.DirectFamilies.Closed
import Midfall.Compiler.DirectFamilies.Compare
import Midfall.Compiler.VmExecution.Run

/-! The Direct validation procedure. The raw family statements must
execute symbolically to completion, leave the lexical scope unchanged,
write only the main accumulator and reserved scratch, and produce the
native weighted polynomial. Empty families leave the main slot unchanged. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Source (Body Table)
open Vm.Execution (Cells)

def liveCells (b : Build) (B : Bindings) : List Nat :=
  b.yp :: b.dest :: (B.addresses ++ (List.range (pool b.gs).length).map b.layout.constPtr)

def slotAgrees (b : Build) (B : Bindings) (s : Slot) : Prop :=
  b.layout.ptr s ∈ B.addresses ∧ B.input.read s = load (b.layout.ptr s)

instance (b : Build) (B : Bindings) (s : Slot) : Decidable (slotAgrees b B s) := by
  unfold slotAgrees
  infer_instance

def Supported (b : Build) (B : Bindings) (O : Output) : Prop :=
  b.layout.Valid b.gs ∧
  b.layout.count = b.gs.length + O.terms.size ∧
  (liveCells b B).Nodup ∧
  (∀ p ∈ liveCells b B, b.layout.free p) ∧
  (∀ g ∈ b.gs, ∀ s ∈ Vm.slots g.2, slotAgrees b B s) ∧
  O.terms.toList.all (covered B) = true

instance (b : Build) (B : Bindings) (O : Output) : Decidable (Supported b B O) := by
  unfold Supported
  infer_instance

def fields (l : Layout) (B : Bindings) : Cells :=
  (l.state, start) :: (((List.range l.count).map fun k => (l.power k, power k)) ++ B.fields)

def writable (l : Layout) (p : Nat) : Prop :=
  p = l.state ∨ l.stack ≤ p ∧ p + 32 ≤ l.stack + 32 * l.stackWords

instance (l : Layout) (p : Nat) : Decidable (writable l p) := by
  unfold writable
  infer_instance

def Writes (l : Layout) (ws : Cells) : Prop := ∀ kv ∈ ws, writable l kv.1

instance (l : Layout) (ws : Cells) : Decidable (Writes l ws) := by
  unfold Writes
  infer_instance

def current (l : Layout) (ws : Cells) : Term := (ws.lookup l.state).getD start

def simulate (fuel : Nat) (cs : Table) (b : Build) (fs : Body) (B : Bindings) : Option Cells :=
  Vm.Execution.run false (fuel + fs.length) (fields b.layout B) [] (closedFamilies cs fs)

def verify (fuel : Nat) (cs : Table) (b : Build) (fs : Body) (B : Bindings) (O : Output) : Bool :=
  decide (Supported b B O) &&
    match simulate fuel cs b fs B with
    | none => false
    | some ws => decide (Writes b.layout ws) && equivalent (current b.layout ws) (expected O)

structure Certificate (fuel : Nat) (cs : Table) (b : Build) (fs : Body)
    (B : Bindings) (O : Output) (ws : Cells) : Prop where
  accepted : Supported b B O
  executed : simulate fuel cs b fs B = some ws
  writes : Writes b.layout ws
  same : equivalent (current b.layout ws) (expected O) = true

theorem verify_iff (fuel : Nat) (cs : Table) (b : Build) (fs : Body)
    (B : Bindings) (O : Output) :
    verify fuel cs b fs B O = true ↔ ∃ ws, Certificate fuel cs b fs B O ws := by
  constructor
  · intro h
    obtain ⟨hok, hr⟩ := Bool.and_eq_true_iff.mp h
    cases hs : simulate fuel cs b fs B with
    | none => rw [hs] at hr; contradiction
    | some ws =>
      rw [hs] at hr
      obtain ⟨hw, he⟩ := Bool.and_eq_true_iff.mp hr
      exact ⟨ws, of_decide_eq_true hok, hs, of_decide_eq_true hw, he⟩
  · rintro ⟨ws, cert⟩
    simp only [verify, cert.executed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨cert.accepted, cert.writes, cert.same⟩

variable {b : Build} {B : Bindings} {O : Output}

theorem Supported.free_y (h : Supported b B O) : b.layout.free b.yp :=
  h.2.2.2.1 _ (by simp [liveCells])

theorem Supported.free_dest (h : Supported b B O) : b.layout.free b.dest :=
  h.2.2.2.1 _ (by simp [liveCells])

theorem Supported.free_inputs (h : Supported b B O) : ∀ p ∈ B.addresses, b.layout.free p :=
  fun p hp => h.2.2.2.1 _ (by simp [liveCells, hp])

theorem Supported.layout (h : Supported b B O) : b.layout.Valid b.gs := h.1

theorem Supported.count (h : Supported b B O) :
    b.layout.count = b.gs.length + O.terms.size := h.2.1

theorem Supported.covers (h : Supported b B O) :
    O.terms.toList.all (covered B) = true := h.2.2.2.2.2

#assert_axioms verify_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured
