import Midfall.Compiler.Coverage.Vm.RuntimeSeed

/-! Initialize the selector accumulators by executing every store of the generated offset loop. -/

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

def offsetState (l : Vm.Plan) (vy : Value) (i : Nat) (xs : Cells) : Machine :=
  ⟨("q_sel_zero_off",.lit (word (32*i))) :: base l vy,xs⟩

def offsetCond (l : Vm.Plan) :=
  yop .lt [yvar "q_sel_zero_off",ylit (l.sortedSimple.length*32)]

def offsetPost : Source.Body :=
  [yset "q_sel_zero_off" (yop .add [yvar "q_sel_zero_off",ylit 32])]

def offsetBody (l : Vm.Plan) : Source.Body :=
  [yexpr (yop .mstore
    [yop .add [ylit l.memory.selectorAccMptr,yvar "q_sel_zero_off"],ylit 0])]

theorem offset_read :
    Eval c (offsetState l vy ix xs) (yvar "q_sel_zero_off") (.lit (word (32*ix))) 1 :=
  Eval.at_local rfl

theorem offset_advance :
    Exec c (offsetState l vy ix xs) (.stmt (.block offsetPost))
      (offsetState l vy (ix+1) xs) 5 := by
  have ha := offset_read (c := c) (l := l) (vy := vy) (ix := ix) (xs := xs)
  have he := ha.addNat (Eval.literal 32)
  rw [← Nat.mul_succ] at he
  exact (Exec.assign (vs := (offsetState l vy (ix+1) xs).vars)
    (i := "q_sel_zero_off") he rfl).single.same rfl rfl

theorem offset_store (h : Board l g B c) (hs : Seed l xs ix 0)
    (hi : ix < l.sortedSimple.length) (vy : Value) :
    ∃ ys, Seed l ys (ix+1) 0 ∧
      Exec c (offsetState l vy ix xs) (.stmt (.block (offsetBody l)))
        (offsetState l vy ix ys) 5 := by
  have hb := h.selector hi
  have ha := (Eval.literal l.memory.selectorAccMptr).addNat
    (offset_read (c := c) (l := l) (vy := vy) (ix := ix) (xs := xs))
  have hz : Computes c (offsetState l vy ix xs) (ylit 0) 0 2 :=
    ⟨.lit 0,Eval.imm _ (by decide),Represents.zero⟩
  obtain ⟨X,hx,he⟩ := hz.store ha (nat_word (by have := hb.1.2; unfold bucket at *; omega))
    hb.2 hb.1.2
  exact ⟨_,hs.clear h hi hx,he.single.same rfl rfl⟩

theorem clear_steps (h : Board l g B c) (vy : Value) (hs : Seed l xs ix 0)
    (hd : ix+d = l.sortedSimple.length) :
    ∃ ys, Seed l ys l.sortedSimple.length 0 ∧
      Exec c (offsetState l vy ix xs) (.loop (offsetCond l) offsetPost (offsetBody l))
        (offsetState l vy l.sortedSimple.length ys) (d+10) := by
  induction d generalizing xs ix with
  | zero =>
    rw [Nat.add_zero] at hd
    subst ix
    refine ⟨xs,hs,?_⟩
    unfold offsetCond
    rw [Nat.mul_comm l.sortedSimple.length]
    exact (Exec.endLoop (offset_read.lessOff (Eval.literal _)) _ _).mono (by decide)
  | succ d ih =>
    have hi : ix < l.sortedSimple.length := by omega
    obtain ⟨ws,hw,he⟩ := offset_store h hs hi vy
    obtain ⟨ys,hy,hr⟩ := ih hw (by omega)
    have ht : Eval c (offsetState l vy ix xs) (offsetCond l) (.lit 1) 2 :=
      offset_read.less (Eval.literal _) (by omega) (by have := h.count; omega)
    exact ⟨ys,hy,(Exec.iter ht he offset_advance hr).mono (by omega)⟩

theorem clear_runs (h : Board l g B c) (vy : Value) (hs : Seed l xs 0 0) :
    ∃ ys, Seed l ys l.sortedSimple.length 0 ∧
      Exec c ⟨base l vy,xs⟩
        (.stmt (clearBuckets l.sortedSimple.length (ylit l.memory.selectorAccMptr)))
        ⟨base l vy,ys⟩ 140 := by
  obtain ⟨ys,hy,hr⟩ := clear_steps h vy hs (Nat.zero_add _)
  have ha : Exec c ⟨base l vy,xs⟩ (.stmts [ylet "q_sel_zero_off" (ylit 0)])
      (offsetState l vy 0 xs) 3 :=
    (Exec.letVal (Eval.literal _) _).single
  exact ⟨ys,hy,(Exec.loop ha rfl hr).mono (by have := h.count; omega)⟩

#assert_axioms offset_advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms offset_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_steps [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_runs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

