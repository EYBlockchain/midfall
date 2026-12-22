/- What the proofs share: the dictionary of the scalar field, the relation `SameV`
   (`docs/AENEAS-PLAN.md` §4.1), and the rules for one step of a loop. -/
import Aeneas
import Proto.Funs
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Transcript
open Aeneas Aeneas.Std Result ControlFlow Error
open Extracted

namespace Proto
open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Not needed by the verifier: a use fails, and a proof that meets one cannot be closed. -/
def unused {α : Type} : Result α := fail .panic

def addD : core.ops.arith.Add (Fr p) (Fr p) (Fr p) := ⟨fun a b => ok (a + b)⟩
def subD : core.ops.arith.Sub (Fr p) (Fr p) (Fr p) := ⟨fun a b => ok (a - b)⟩
def mulD : core.ops.arith.Mul (Fr p) (Fr p) (Fr p) := ⟨fun a b => ok (a * b)⟩
def sumD : core.iter.traits.accum.Sum (Fr p) (Fr p) := ⟨fun _ _ => unused⟩
def prodD : core.iter.traits.accum.Product (Fr p) (Fr p) := ⟨fun _ _ => unused⟩
def cloneD {α : Type} : core.clone.Clone α := ⟨ok, fun _ b => ok b⟩

/-- The dictionary without `pow_vartime`, which Rust defines from the other operations. -/
def frField₀ (p : ℕ) [Fact (Nat.Prime p)] : ff.Field (Fr p) where
  ZERO := ok 0
  ONE := ok 1
  corecmpEqInst := { partialEqInst := { eq := fun a b => ok (decide (a = b)) } }
  coremarkerCopyInst := { cloneInst := cloneD }
  corecloneCloneInst := cloneD
  coredefaultDefaultInst := ⟨ok 0⟩
  corefmtDebugInst := ⟨fun _ _ => unused⟩
  subtleConditionallySelectableInst :=
    ⟨{ cloneInst := cloneD }, fun a b (c : Bool) => ok (if c then b else a)⟩
  subtleConstantTimeEqInst := ⟨fun a b => ok (decide (a = b) : Bool)⟩
  coreopsarithNegInst := ⟨fun a => ok (-a)⟩
  coreopsarithAddInst := addD
  coreopsarithSubInst := subD
  coreopsarithMulInst := mulD
  coreitertraitsaccumSumInst := sumD
  coreitertraitsaccumProductInst := prodD
  coreopsarithAddSelfSharedSelfSelfInst := addD
  coreopsarithSubSelfSharedSelfSelfInst := subD
  coreopsarithMulSelfSharedSelfSelfInst := mulD
  coreitertraitsaccumSumSelfSharedSelfInst := sumD
  coreitertraitsaccumProductSelfSharedSelfInst := prodD
  coreopsarithAddAssignInst := ⟨fun a b => ok (a + b)⟩
  coreopsarithSubAssignInst := ⟨fun a b => ok (a - b)⟩
  coreopsarithMulAssignInst := ⟨fun a b => ok (a * b)⟩
  coreopsarithAddAssignSelfSharedSelfInst := ⟨fun a b => ok (a + b)⟩
  coreopsarithSubAssignSelfSharedSelfInst := ⟨fun a b => ok (a - b)⟩
  coreopsarithMulAssignSelfSharedSelfInst := ⟨fun a b => ok (a * b)⟩
  random := fun _ _ => unused
  square a := ok (a * a)
  double a := ok (a + a)
  invert a := ok (if a = 0 then none else some a⁻¹ : Option (Fr p))
  sqrt_ratio := fun _ _ => unused
  pow_vartime := fun _ _ _ => unused

/-- **The dictionary of `ff::Field` for the scalar field**, from Mathlib's operations. The power
    is Rust's own code (square and multiply), translated. -/
def frField (p : ℕ) [Fact (Nat.Prime p)] : ff.Field (Fr p) :=
  { frField₀ p with pow_vartime := fun I a e => ff.Field.pow_vartime.default (frField₀ p) I a e }

section Dictionary
/-! One lemma for each operation that the translated code uses. -/
@[simp] theorem fr_zero : (frField p).ZERO = ok 0 := rfl
@[simp] theorem fr_one : (frField p).ONE = ok 1 := rfl
@[simp] theorem fr_mul (a b : Fr p) : (frField p).coreopsarithMulInst.mul a b = ok (a * b) := rfl
@[simp] theorem fr_sub (a b : Fr p) : (frField p).coreopsarithSubInst.sub a b = ok (a - b) := rfl
@[simp] theorem fr_add_assign (a b : Fr p) :
    (frField p).coreopsarithAddAssignInst.add_assign a b = ok (a + b) := rfl
@[simp] theorem fr_mul_assign (a b : Fr p) :
    (frField p).coreopsarithMulAssignSelfSharedSelfInst.mul_assign a b = ok (a * b) := rfl
@[simp] theorem fr_eq (a b : Fr p) :
    (frField p).corecmpEqInst.partialEqInst.eq a b = ok (decide (a = b)) := rfl
end Dictionary

/-- The lengths of two slices as machine words are equal when they are equal. -/
theorem len_eq {α β : Type} (a : Slice α) (b : Slice β) :
    Slice.len a = Slice.len b ↔ a.val.length = b.val.length := by
  constructor
  · intro h; have := congrArg UScalar.val h; simpa using this
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

/-- A Rust function without `Err`, against the port. -/
def SameV {α β : Type} (R : α → β → Prop) (x : Result α) (y : Except Fault β) : Prop :=
  match y with
  | .ok b => ∃ a, x = ok a ∧ R a b
  | .error _ => ∃ e, x = fail e

/-- A specification of the library says that the call ends and does not fail. -/
theorem spec_imp_exists {α : Type} {x : Result α} {P : α → Prop} (h : WP.spec x P) :
    ∃ v, x = ok v ∧ P v := by
  cases x with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- One step of a loop. -/
theorem loop_eq {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do
      let r ← body x
      match r with | cont y => loop body y | done y => ok y) := by
  rw [loop]; rfl

/-- A step that goes on. The body is only looked at in `h`, so the loop keeps its short form. -/
theorem loop_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α}
    (h : body x = ok (cont y)) : loop body x = loop body y := by rw [loop_eq, h]; simp

/-- A step that ends. -/
theorem loop_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (done y)) : loop body x = ok y := by rw [loop_eq, h]; simp

/-- A step that fails. -/
theorem loop_fail {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {e : Aeneas.Std.Error}
    (h : body x = fail e) : loop body x = fail e := by rw [loop_eq, h]; simp

end Proto
