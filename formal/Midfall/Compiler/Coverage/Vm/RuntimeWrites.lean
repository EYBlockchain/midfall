import Midfall.Compiler.Coverage.Vm.RuntimeRegisters

/-! Ordered memory writes and stack occupancy for the interpreter. -/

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

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering.GenAst (yop ylit yvar ylet yset yfor yblock yif yexpr qvmLoopPre)
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM (b2w)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies}
  {block pre post : Source.Body} {ix j ix' j' : Nat} {vy top top' : Value}
  {op : Vm.Execution.Arithmetic} {ops : List Arithmetic.Op}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {flag flag' : Bool} {ns es : Locals}
  {dep dep' : Nat} {D : Code}

variable {stk stk' : List Formal.Algebra} {A : Nat → Formal.Algebra}
  {ws : Cells} {k₀ : Nat} {op₀ : Arithmetic.Op}

def Written (ws : Cells) (p : Nat) (α : Formal.Algebra) : Prop :=
  ∃ X, ws.lookup p = some X ∧ form X = α

namespace Written

theorem read (h : Written xs p α) : At c xs p α := by
  obtain ⟨_,hx,he⟩ := h
  exact At.get hx he

theorem push (h : form X = α) : Written ((p,X) :: xs) p α :=
  ⟨X,by simp,h⟩

theorem frame (h : Written xs p α) (hp : p ≠ k) :
    Written ((k,X) :: xs) p α := by
  unfold Written
  simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr hp]
  exact h

theorem rewrite (h : Written xs p α) (he : α = β) : Written xs p β := he ▸ h

end Written

def Preserves (l : Vm.Plan) (xs ys : Cells) :=
  ∀ p < l.memory.quotientStackMptr, ys.lookup p = xs.lookup p

theorem Preserves.refl : Preserves l xs xs := fun _ _ => rfl

theorem Preserves.trans (h : Preserves l xs ys) (h' : Preserves l ys ws) : Preserves l xs ws :=
  fun p hp => (h' p hp).trans (h p hp)

theorem Preserves.written (h : Preserves l xs ys) (hw : Written xs p α)
    (hp : p < l.memory.quotientStackMptr) : Written ys p α := by
  unfold Written
  rw [h p hp]
  exact hw

theorem Preserves.push : Preserves l xs ((wordAt l j,X) :: xs) := by
  intro p hp
  have h : p ≠ wordAt l j := by unfold wordAt; omega
  rw [List.lookup_cons,beq_eq_false_iff_ne.mpr h]

def Backed (l : Vm.Plan) (xs : Cells) : List Formal.Algebra → Prop
  | [] => True
  | u :: us => Written xs (wordAt l us.length) u ∧ Backed l xs us

def Stack (l : Vm.Plan) (xs : Cells) (top : Value) : List Formal.Algebra → Prop
  | [] => True
  | u :: us => Represents top u ∧ Backed l xs us

def busy (stk : List Formal.Algebra) := !stk.isEmpty
def depth (stk : List Formal.Algebra) := stk.length - 1

def atOp (l : Vm.Plan) (g : PlannedQuotient) (vy : Value) (ix : Nat) (top : Value)
    (stk : List Formal.Algebra) (ns : Locals) (ws : Cells) :=
  state l g vy ix (depth stk) top (busy stk) ns ws

theorem Backed.frame (h : Backed l xs stk) (hj : stk.length ≤ j) :
    Backed l ((wordAt l j,X) :: xs) stk := by
  induction stk with
  | nil => trivial
  | cons u us ih =>
    rw [List.length_cons] at hj
    rw [Backed] at h ⊢
    exact ⟨h.1.frame (by unfold wordAt; omega),ih h.2 (by omega)⟩

theorem Backed.spill (h : Stack l xs top (α :: stk)) :
    Backed l ((wordAt l stk.length,top.reduce) :: xs) (α :: stk) :=
  ⟨Written.push h.1.2,h.2.frame le_rfl⟩

theorem at_nil : atOp l g vy ix top [] ns xs = state l g vy ix 0 top false ns xs := rfl

theorem at_cons :
    atOp l g vy ix top (α :: stk) ns xs = state l g vy ix stk.length top true ns xs := rfl

theorem slot_add (l : Vm.Plan) (j : Nat) : wordAt l (j+1) = wordAt l j + 32 := by
  unfold wordAt
  omega

theorem pc_add (l : Vm.Plan) (ix j : Nat) :
    word (startPC l+ix) + word j = word (startPC l+(ix+j)) := by
  rw [add,Nat.add_assoc]

theorem word_add (l : Vm.Plan) (j : Nat) :
    word (wordAt l j) + word 32 = word (wordAt l (j+1)) := by rw [add,slot_add]

#assert_axioms Written.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Written.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Written.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Written.rewrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.refl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.written [propext, Classical.choice, Quot.sound] native []
#assert_axioms Preserves.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Backed.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Backed.spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms at_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms at_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms slot_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms pc_add [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_add [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

