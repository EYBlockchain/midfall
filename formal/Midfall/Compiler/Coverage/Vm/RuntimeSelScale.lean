import Midfall.Compiler.Coverage.Vm.RuntimeSelHead

/-! Lazy selector multiplication using the exact power-table register and its zero-gap branch. -/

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

open Qvm.Emit (bytes Octets bytes_append)
open Midfall.Generator.PlanNew (usedHas)
variable {ops' : List Arithmetic.Op}

variable {M M' : Formal.Algebra} {A' : Nat → Formal.Algebra}

def selectLocals (j k : Nat) (top : Value) (ns : Locals) :=
  withEval top (selectEnv j k ns)

def targetLocals (l : Vm.Plan) (j k : Nat) (top : Value) (ns : Locals) :=
  ("q_target_ptr",Value.lit (word (bucket l j))) :: selectLocals j k top ns

def accLocals (l : Vm.Plan) (j k : Nat) (top : Value) (ns : Locals) (v : Value) :=
  ("q_sel_acc",v) :: targetLocals l j k top ns

theorem quiet.acc (h : quiet ns) (l : Vm.Plan) (j k : Nat) (top v : Value) :
    quiet (accLocals l j k top ns v) :=
  (((h.select j k).withEval top).more (i := "q_target_ptr") _ rfl).more _ rfl

theorem selector_ptr :
    Eval c (state l g vy ix 0 top false (selectLocals j k top ns) xs)
      (yop .add [ylit l.memory.selectorAccMptr,yop .shl [ylit 5,yvar "q_sel_idx"]])
      (.lit (word (bucket l j))) 3 :=
  Eval.addNat (Eval.imm _ (d := 2) (by decide))
    ((Eval.at_local (x := .lit (word j)) rfl).wordOffset)

theorem power_ptr (h : Board l g B c) :
    Eval c (state l g vy ix 0 top false (accLocals l j k top ns x) xs)
      (yop .add [ylit g.program.selectorPowerMptr,yop .shl [ylit 5,yvar "q_sel_gap"]])
      (.lit (word (powerAt l k))) 3 := by
  rw [h.addr.powers]
  exact Eval.addNat (Eval.imm _ (d := 2) (by decide))
    ((Eval.at_local (x := .lit (word k)) rfl).wordOffset)

theorem scale_gap (h : Board l g B c) (hn : quiet ns)
    (hs : Core l g xs M A) (hk : k ≤ g.program.selectorMaxPower) (hv : Represents x (A j))
    (vy top : Value) (ix : Nat) :
    ∃ z, Represents z (A j * batch l ^ k) ∧
      Exec c (state l g vy ix 0 top false (accLocals l j k top ns x) xs)
        (.stmt (scaleByGap g.program (yvar "r")))
        (state l g vy ix 0 top false (accLocals l j k top ns z) xs) 16 := by
  let σ := state l g vy ix 0 top false (accLocals l j k top ns x) xs
  have he : Eval c σ (yvar "q_sel_gap") (.lit (word k)) 1 := Eval.at_local rfl
  by_cases hk' : k = 0
  · subst k
    refine ⟨x,by simpa using hv,?_⟩
    exact (Exec.skip he _).mono (by decide)
  have hz := h.width
  have hp := hs.powerAtExpr (s := σ) h hk (by omega) (power_ptr h)
  have ha : Computes c σ (yvar "q_sel_acc") (A j) 4 :=
    ⟨x,Eval.var rfl (by decide),hv⟩
  have hu := hn.acc l j k top x
  obtain ⟨z,hx,hv'⟩ := ha.times hp (hu.mod.mono (by decide))
  have hw : Exec c σ (.stmt (yset "q_sel_acc"
      (yop .mulmod [yvar "q_sel_acc",yop .mload [yop .add [ylit g.program.selectorPowerMptr,
        yop .shl [ylit 5,yvar "q_sel_gap"]]],yvar "r"])))
      (state l g vy ix 0 top false (accLocals l j k top ns z) xs) 6 :=
    Exec.assign hx rfl
  have hf := hw.single.same rfl rfl
  exact ⟨z,hv',(Exec.branch he (word_ne (by omega) hk') hf).mono (by decide)⟩

#assert_axioms quiet.acc [propext, Classical.choice, Quot.sound] native []
#assert_axioms selector_ptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_ptr [propext, Classical.choice, Quot.sound] native []
#assert_axioms scale_gap [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

