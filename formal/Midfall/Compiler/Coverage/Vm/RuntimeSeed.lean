import Midfall.Compiler.Coverage.Vm.RuntimeDrive

/-! Prepare the live challenge, result accumulator and VM registers. Track partial initialization of selector and power arrays. -/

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

structure Seed (l : Vm.Plan) (xs : Cells) (n k : Nat) : Prop where
  room : Room l xs
  main : Written xs (mainSlot l) 0
  buckets : Buckets l xs n (fun _ => 0)
  powers : Powers l xs k

namespace Seed

theorem fresh (h : Board l g B c) (hx : form X = 0) :
    Seed l [(mainSlot l,X)] 0 0 :=
  ⟨Room.push (by simp [Room]) h.allowMain,Written.push hx,
    fun _ hi => (Nat.not_lt_zero _ hi).elim,fun i hi hi' => by omega⟩

theorem clear (hs : Seed l xs n 0) (h : Board l g B c) (hn : n < l.sortedSimple.length)
    (hx : form X = 0) :
    Seed l ((bucket l n,X) :: xs) (n+1) 0 := by
  have := h.bucketBefore hn
  refine ⟨hs.room.push (h.allowBucket hn),hs.main.frame (by omega),?_,
    fun i hi hi' => by omega⟩
  intro i hi
  by_cases he : i = n
  · subst i; exact Written.push hx
  · exact (hs.buckets i (by omega)).frame (by unfold bucket; omega)

theorem power (hs : Seed l xs l.sortedSimple.length k) (h : Board l g B c)
    (hk : k < g.program.selectorMaxPower) (hx : form X = batch l ^ (k+1)) :
    Seed l ((powerAt l (k+1),X) :: xs) l.sortedSimple.length (k+1) := by
  refine ⟨hs.room.push (h.allowPower hk (Nat.succ_pos _)),
    hs.main.frame (by unfold powerAt; omega),?_,?_⟩
  · intro i hi
    have := h.bucketBefore hi
    exact (hs.buckets i hi).frame (by unfold powerAt; omega)
  · intro i hi hi'
    by_cases he : i = k+1
    · subst i; exact Written.push hx
    · exact (hs.powers i hi (by omega)).frame (by unfold powerAt; omega)

theorem done (hs : Seed l xs l.sortedSimple.length g.program.selectorMaxPower) :
    Core l g xs 0 (fun _ => 0) :=
  ⟨hs.room,hs.main,hs.buckets,hs.powers⟩

end Seed

theorem prepare_runs (h : Board l g B c) :
    ∃ vy xs, Represents vy (batch l) ∧ Seed l xs 0 0 ∧
      Exec c ⟨[],[]⟩ (.stmts (prepare g.program (ylit (ySlot l)))) ⟨base l vy,xs⟩ 12 := by
  obtain ⟨vy,hy,he⟩ := h.access.y.expr (s := ⟨[],[]⟩)
    (by have := h.storage.batch.1.2; omega)
  have hz : Computes c ⟨base l vy,[]⟩ (ylit 0) 0 1 :=
    ⟨.lit 0,Eval.literal 0,Represents.zero⟩
  obtain ⟨X,hx,hs⟩ := hz.put le_rfl h.main.2 h.main.1.2
  rw [prepare,h.addr.code,h.addr.key,h.addr.eval]
  refine ⟨vy,_,he,Seed.fresh h hx,?_⟩
  exact ((Exec.letVal hy "y").cons ((Exec.letVal (Eval.literal (pool l)) "q_const_mptr").cons
    ((Exec.letVal (Eval.literal (startPC l)) "q_program_mptr").cons hs.single))).mono (by decide)

theorem registers_run (h : Board l g B c) (vy : Value) (xs : Cells) :
    Exec c ⟨base l vy,xs⟩ (.stmts (registers g.program))
      (atOp l g vy 0 (.lit 0) [] [] xs) 12 := by
  have hp : Eval c ⟨base l vy,xs⟩ (yvar "q_program_mptr") (.lit (word (startPC l))) 1 :=
    Eval.at_local rfl
  have hp' : Eval c ⟨("q_pc",.lit (word (startPC l))) :: base l vy,xs⟩
      (yvar "q_program_mptr") (.lit (word (startPC l))) 1 := Eval.at_local rfl
  rw [registers,h.addr.stack]
  exact ((Exec.letVal hp "q_pc").cons
    ((Exec.letVal (hp'.addNat (Eval.literal g.program.len)) "q_end").cons
    ((Exec.letVal (Eval.literal l.memory.quotientStackMptr) "q_sp").cons
    ((Exec.letVal (Eval.literal 0) "q_top").cons
    (Exec.letVal (Eval.literal 0) "q_has_top").single)))).mono (by decide)

#assert_axioms Seed.fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seed.clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seed.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seed.done [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepare_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms registers_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

