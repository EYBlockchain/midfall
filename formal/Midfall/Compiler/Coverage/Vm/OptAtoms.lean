import Midfall.Compiler.Coverage.Vm.OptViews
import Midfall.Compiler.Coverage.Vm.LiteralVerified

/-! A formula denotes a polynomial over the actual Direct addresses. Each optimized load must be a gate operand or an immutable coefficient. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

abbrev Coeff := Formal.Algebra

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

def original (b : Build) (l : Slot) : Prop :=
  ∃ g ∈ b.gs, l ∈ Vm.slots g.2

def genuine (b : Build) (z : Formula) : Prop := ∀ l ∈ Vm.slots z, original b l

theorem genuine.sum : genuine b (.sum z₁ z₂) ↔ genuine b z₁ ∧ genuine b z₂ := by
  simp only [genuine,Vm.slots,List.forall_mem_append]

theorem genuine.product : genuine b (.product z₁ z₂) ↔ genuine b z₁ ∧ genuine b z₂ := by
  simp only [genuine,Vm.slots,List.forall_mem_append]

theorem genuine.constant (b : Build) (v : FrR) : genuine b (.constant v) := by
  simp [genuine,Vm.slots]

noncomputable def value (b : Build) : Formula → Coeff
  | .constant c => scalar c
  | .simpleSelector _ => 1
  | .slot l => form (Direct.Structured.load (b.layout.ptr l))
  | .negated x => -value b x
  | .sum x y => value b x + value b y
  | .product x y => value b x * value b y

theorem native {B : Bindings} {O : Output} (hs : Direct.Structured.Supported b B O)
    (hz : genuine b z) : form (Vm.Execution.gate B.input z) = value b z := by
  induction z with
  | constant => rfl
  | simpleSelector => simp only [Vm.Execution.gate,value,form,Formal.scalar_one]
  | slot l =>
    obtain ⟨r,hr,hl⟩ := hz l List.mem_cons_self
    rw [Vm.Execution.gate,(hs.2.2.2.2.1 r hr l hl).2]
    rfl
  | negated z ih => rw [Vm.Execution.gate,form,value,ih hz]
  | sum x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.sum.mp hz
    rw [Vm.Execution.gate,Formal.form_plus,value,hx h₁,hy h₂]
  | product x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.product.mp hz
    rw [Vm.Execution.gate,Formal.form_times,value,hx h₁,hy h₂]

inductive InputCell (b : Build) : Nat → Coeff → Prop where
  | slot {l : Slot} : original b l →
      InputCell b (b.layout.ptr l) (form (Direct.Structured.load (b.layout.ptr l)))
  | fixed {v : FrR} : v ∈ Direct.pool b.gs →
      InputCell b (b.layout.constPtr ((Direct.pool b.gs).idxOf v)) (scalar v)

theorem InputCell.word (h : InputCell b p a) (hp : Writes.Printed b.layout b.gs) :
    Writes.Word p := by
  cases h with
  | slot h =>
    obtain ⟨row,hr,hl⟩ := h
    exact ⟨hp.slots _ hr _ hl,(Direct.slot_bound hp.valid.1 hr hl).2.2.1⟩
  | fixed h =>
    exact ⟨hp.const.trans (Nat.le_add_right _ _),(Direct.pool_bound hp.valid.1 h).2.1⟩

theorem inputCell (hz : genuine b z) (hl : Emit.location b z = some p) :
    InputCell b p (value b z) := by
  cases z <;> try contradiction
  · rw [Emit.location] at hl
    split at hl
    · obtain rfl := Option.some.inj hl
      exact .fixed (by assumption)
    · contradiction
  · rename_i s
    have hu : b.layout.ptr s = p := by rw [Layout.ptr,show b.layout.resolve s = _ from hl]; rfl
    subst p
    exact .slot (hz s List.mem_cons_self)

#assert_axioms genuine.sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms genuine.product [propext, Classical.choice, Quot.sound] native []
#assert_axioms genuine.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms native [propext, Classical.choice, Quot.sound] native []
#assert_axioms InputCell.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms inputCell [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
