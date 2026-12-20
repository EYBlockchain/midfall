import Midfall.Compiler.Coverage.Vm.RuntimeClear

/-! Compute the successive powers used in the sparse selector fold by executing the actual Yul loop, including challenge zero. -/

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

open Fold (Bucket validGaps gapFor)
open Midfall.Generator (QuotientIdentity)
variable {terms : List Vm.Term} {ls : List Bucket} {gs : List (Option Nat)}
  {key gap : Nat} {bk : Bucket} {row : Stream} {ids : List QuotientIdentity}

open Midfall.Generator (QuotientProgramItem ConstraintSystemMeta)
open Midfall.Generator.QuotientBlocks (QuotientIdentityParts)
open Qvm.Emit (Placed tree)
open Midfall.CheckedGenerator.Arithmetic (emit values stack fold packet peak)
variable {frame : Vm.Frame} {expr : Direct.Expr FrR} {idn : QuotientIdentity}
  {rows : Direct.Gates} {parts : QuotientIdentityParts}
  {rest : List QuotientProgramItem} {ts : List QuotientIdentity}

open Midfall.CheckedGenerator.Arithmetic (constants)
open Qvm.Trace (regular)
open Midfall.Generator (SelectorFoldPlan)

variable {vk : Key}

def withPower (l : Vm.Plan) (vy x : Value) (xs : Cells) : Machine :=
  ⟨("q_y_power",x) :: base l vy,xs⟩

def powerState (l : Vm.Plan) (vy x : Value) (i : Nat) (xs : Cells) : Machine :=
  ⟨("q_y_power_i",.lit (word (i+1))) :: (withPower l vy x xs).vars,xs⟩

def powerCond (p : QuotientProgram) :=
  yop .lt [yvar "q_y_power_i",ylit (p.selectorMaxPower+1)]

def powerPost : Source.Body := [yset "q_y_power_i" (yop .add [yvar "q_y_power_i",ylit 1])]

def powerBody (p : QuotientProgram) : Source.Body :=
  [yset "q_y_power" (yop .mulmod [yvar "q_y_power",yvar "y",yvar "r"]),
   yexpr (yop .mstore [yop .add [ylit p.selectorPowerMptr,yop .shl [ylit 5,yvar "q_y_power_i"]],
     yvar "q_y_power"])]

theorem power_read :
    Eval c (powerState l vy x ix xs) (yvar "q_y_power_i") (.lit (word (ix+1))) 1 :=
  Eval.at_local rfl

theorem power_advance :
    Exec c (powerState l vy x ix xs) (.stmt (.block powerPost))
      (powerState l vy x (ix+1) xs) 5 :=
  (Exec.assign (vs := (powerState l vy x (ix+1) xs).vars) (i := "q_y_power_i")
    (power_read.addNat (Eval.literal 1)) rfl).single.same rfl rfl

theorem power_write (h : Board l g B c) (hs : Seed l xs l.sortedSimple.length ix)
    (hi : ix < g.program.selectorMaxPower) (hy : Represents vy (batch l))
    (hx : Represents x (batch l ^ ix)) :
    ∃ z ys, Represents z (batch l ^ (ix+1)) ∧ Seed l ys l.sortedSimple.length (ix+1) ∧
      Exec c (powerState l vy x ix xs) (.stmt (.block (powerBody g.program)))
        (powerState l vy z ix ys) 9 := by
  let σ := powerState l vy x ix xs
  have h₁ : Eval c σ (yvar "q_y_power") x 1 := .at_local rfl
  have h₂ : Eval c σ (yvar "y") vy 1 := .at_local rfl
  have h₃ : Eval c σ (yvar "r") (.lit modulus) 1 := .at_local rfl
  let z := Value.field (times x.reduce vy.reduce)
  have hz : Represents z (batch l ^ (ix+1)) := by rw [pow_succ]; exact hx.mul hy
  let τ := powerState l vy z ix xs
  have hw : Exec c σ (.stmt (yset "q_y_power"
      (yop .mulmod [yvar "q_y_power",yvar "y",yvar "r"]))) τ 3 :=
    Exec.assign (vs := τ.vars) (h₁.mulmod h₂ h₃) rfl
  have ha : Eval c τ (yop .add [ylit g.program.selectorPowerMptr,
      yop .shl [ylit 5,yvar "q_y_power_i"]]) (.lit (word (powerAt l (ix+1)))) 3 := by
    rw [h.addr.powers]
    exact (Eval.imm _ (by decide)).addNat power_read.wordOffset
  have hv : Computes c τ (yvar "q_y_power") (batch l ^ (ix+1)) 3 :=
    ⟨z,.var rfl (by decide),hz⟩
  have hh := h.power (j := ix+1) hi (Nat.succ_pos _)
  obtain ⟨X,hX,he⟩ := hv.store ha (nat_word (by have := hh.1.2; omega)) hh.2 hh.1.2
  exact ⟨z,_,hz,hs.power h hi hX,((hw.cons he.single).same rfl rfl).mono (by decide)⟩

theorem power_steps (h : Board l g B c) (hs : Seed l xs l.sortedSimple.length ix)
    (hd : ix+d = g.program.selectorMaxPower) (hy : Represents vy (batch l))
    (hx : Represents x (batch l ^ ix)) :
    ∃ z ys, Core l g ys 0 (fun _ => 0) ∧
      Exec c (powerState l vy x ix xs)
        (.loop (powerCond g.program) powerPost (powerBody g.program))
        (powerState l vy z g.program.selectorMaxPower ys) (d+10) := by
  induction d generalizing xs ix x with
  | zero =>
    rw [Nat.add_zero] at hd
    subst ix
    exact ⟨x,xs,hs.done,(Exec.endLoop (power_read.lessOff (Eval.literal _)) _ _).mono (by decide)⟩
  | succ d ih =>
    have hi : ix < g.program.selectorMaxPower := by omega
    obtain ⟨w,ws,hw,hs',he⟩ := power_write h hs hi hy hx
    obtain ⟨z,ys,hz,hr⟩ := ih hs' (by omega) hw
    have ht : Eval c (powerState l vy x ix xs) (powerCond g.program) (.lit 1) 2 :=
      power_read.less (Eval.literal _) (by omega) (by have := h.width; omega)
    exact ⟨z,ys,hz,(Exec.iter ht he power_advance hr).mono (by omega)⟩

theorem power_runs (h : Board l g B c) (hs : Seed l xs l.sortedSimple.length 0)
    (hy : Represents vy (batch l)) :
    ∃ ys, Core l g ys 0 (fun _ => 0) ∧
      Exec c ⟨base l vy,xs⟩ (.stmt (makePowers g.program (yvar "r"))) ⟨base l vy,ys⟩ 860 := by
  have hx : Represents (.lit 1) (batch l ^ 0) := by rw [pow_zero]; exact Represents.one
  obtain ⟨z,ys,hz,hr⟩ := power_steps h hs (Nat.zero_add _) hy hx
  have ha : Exec c ⟨base l vy,xs⟩ (.stmt (ylet "q_y_power" (ylit 1)))
      (withPower l vy (.lit 1) xs) 2 :=
    Exec.letVal (Eval.literal _) _
  have hi : Exec c (withPower l vy (.lit 1) xs) (.stmts [ylet "q_y_power_i" (ylit 1)])
      (powerState l vy (.lit 1) 0 xs) 3 :=
    (Exec.letVal (Eval.literal _) _).single
  exact ⟨ys,hz,((ha.cons (Exec.loop hi rfl hr).single).scope rfl).mono
    (by have := h.width; omega)⟩

#assert_axioms power_advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_write [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_steps [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_runs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

