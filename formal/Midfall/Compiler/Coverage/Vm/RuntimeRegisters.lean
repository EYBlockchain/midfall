import Midfall.Compiler.Coverage.Vm.RuntimeBoard

/-! Actual interpreter stack of named local variables, separated from opcode-local lexical scopes. -/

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

def base (l : Vm.Plan) (vy : Value) : Locals :=
  [("q_program_mptr",.lit (word (startPC l))),("q_const_mptr",.lit (word (pool l))),("y",vy)]

def bit (flag : Bool) : U256 := if flag then 1 else 0

def state (l : Vm.Plan) (g : PlannedQuotient) (vy : Value) (ix dep : Nat) (top : Value)
    (flag : Bool) (ns : Locals) (ws : Cells) : Machine :=
  ⟨ns ++ [("q_has_top",.lit (bit flag)),("q_top",top),("q_sp",.lit (word (wordAt l dep))),
   ("q_end",.lit (word (startPC l + g.program.len))),("q_pc",.lit (word (startPC l+ix)))] ++
    base l vy,ws⟩

def quiet (ns : Locals) : Prop :=
  ((ns.map Prod.fst).all (fun i => !((regNames ++ ["r"]).contains i))) = true

theorem quiet.fresh {name : String} (h : quiet ns) (hi : (regNames ++ ["r"]).contains i = true)
    (hm : (name,x) ∈ ns) : name ≠ i := by
  intro he
  have hg := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  simp only [he,hi,Bool.not_true,Bool.false_eq_true] at hg

theorem quiet.get (h : quiet ns) (hi : (regNames ++ ["r"]).contains i = true)
    (hv : Vm.Execution.get i es = some x) :
    Vm.Execution.get i (ns ++ es) = some x := by
  induction ns with
  | nil => exact hv
  | cons a ns ih =>
    rcases a with ⟨j,v⟩
    rw [List.cons_append,Vm.Execution.get,ite_eq_right (h.fresh hi List.mem_cons_self)]
    exact ih (Bool.and_eq_true_iff.mp h).2

theorem quiet.set (h : quiet ns) (hi : (regNames ++ ["r"]).contains i = true)
    (hv : Vm.Execution.update i x es = some vs) :
    Vm.Execution.update i x (ns ++ es) = some (ns ++ vs) := by
  induction ns with
  | nil => exact hv
  | cons a ns ih =>
    rcases a with ⟨j,v⟩
    rw [List.cons_append,Vm.Execution.update,ite_eq_right (h.fresh hi List.mem_cons_self),
      ih (Bool.and_eq_true_iff.mp h).2]
    rfl

namespace quiet

theorem hasTop (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_has_top") (.lit (bit flag)) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem topVal (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_top") (top) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem sp (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_sp") (.lit (word (wordAt l dep))) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem pc (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_pc") (.lit (word (startPC l+ix))) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem endPC (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_end") (.lit (word (startPC l+g.program.len))) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem consts (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_const_mptr") (.lit (word (pool l))) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem program (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "q_program_mptr") (.lit (word (startPC l))) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem challenge (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "y") (vy) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem mod (h : quiet ns) :
    Eval c (state l g vy ix dep top flag ns xs) (yvar "r") (.lit modulus) 1 := by
  apply Eval.at_local
  rw [state]; dsimp only
  rw [List.append_assoc]
  exact h.get rfl rfl

theorem set_hasTop (h : quiet ns)
    (he : Eval c (state l g vy ix dep top flag ns xs) e (.lit (bit flag')) d) :
    Exec c (state l g vy ix dep top flag ns xs) (.stmt (yset "q_has_top" e))
      (state l g vy ix dep top flag' ns xs) (d+1) := by
  apply Exec.assign he
  simp only [state,List.append_assoc]
  exact h.set rfl rfl

theorem set_topVal (h : quiet ns)
    (he : Eval c (state l g vy ix dep top flag ns xs) e (top') d) :
    Exec c (state l g vy ix dep top flag ns xs) (.stmt (yset "q_top" e))
      (state l g vy ix dep top' flag ns xs) (d+1) := by
  apply Exec.assign he
  simp only [state,List.append_assoc]
  exact h.set rfl rfl

theorem set_sp (h : quiet ns)
    (he : Eval c (state l g vy ix dep top flag ns xs) e (.lit (word (wordAt l dep'))) d) :
    Exec c (state l g vy ix dep top flag ns xs) (.stmt (yset "q_sp" e))
      (state l g vy ix dep' top flag ns xs) (d+1) := by
  apply Exec.assign he
  simp only [state,List.append_assoc]
  exact h.set rfl rfl

theorem set_pc (h : quiet ns)
    (he : Eval c (state l g vy ix dep top flag ns xs) e (.lit (word (startPC l+ix'))) d) :
    Exec c (state l g vy ix dep top flag ns xs) (.stmt (yset "q_pc" e))
      (state l g vy ix' dep top flag ns xs) (d+1) := by
  apply Exec.assign he
  simp only [state,List.append_assoc]
  exact h.set rfl rfl

end quiet

theorem state_scope (h :
    Exec c (state l g vy ix dep top flag ns xs) (.stmts block)
      (state l g vy ix' dep' top' flag' (es ++ ns) ys) d)
    (hn : Pow.nonshadow block = true) :
    Exec c (state l g vy ix dep top flag ns xs) (.stmt (.block block))
      (state l g vy ix' dep' top' flag' ns ys) (d+1) := by
  have he := h.scope hn
  simpa only [popScope,restore,state,List.append_assoc,List.length_append,List.length_cons,
    List.length_nil,Nat.add_sub_cancel,
    List.drop_left] using he

#assert_axioms quiet.fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.get [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.hasTop [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.topVal [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.sp [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.pc [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.endPC [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.consts [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.program [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.mod [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.set_hasTop [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.set_topVal [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.set_sp [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.set_pc [propext, Classical.choice, Quot.sound] native []
#assert_axioms state_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

