import Midfall.Compiler.Coverage.Vm.RuntimeConstant

/-! Dereference of a validated relative operand, including register spill and lexical restoration. -/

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

open Midfall.Generator (qMemTheta qMemInstanceEval)
open Midfall.CheckedGenerator.Arithmetic (four)

theorem quiet.more (h : quiet ns) {i : String} (x : Value)
    (hi : (regNames ++ ["r"]).contains i = false) : quiet ((i,x) :: ns) :=
  Bool.and_eq_true_iff.mpr ⟨by simp only [hi,Bool.not_false],h⟩

def ptrEnv (p : Nat) (es : Locals) := ("q_ptr",Value.lit (word p)) :: es

theorem quiet.ptrEnv (h : quiet ns) (p : Nat) : quiet (Interpret.ptrEnv p ns) :=
  h.more _ rfl

theorem read_pointer (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hp : p ∈ B.addresses) (vy : Value) (ix : Nat) :
    ∃ x ys, Room l ys ∧ Preserves l xs ys ∧ Stack l ys x (form (.load (0,p)) :: stk) ∧
      Exec c (atOp l g vy ix top stk (ptrEnv p ns) xs) (.stmts (readPtr g.program))
        (state l g vy ix stk.length x true (ptrEnv p ns) ys) 15 := by
  have hl := hn.ptrEnv p
  obtain ⟨ys,hy,hq,hb,hspill⟩ := push_spill h hl hr hs hd vy ix
  have hw := h.storage.inputs p hp
  have he : Eval c (state l g vy ix stk.length top (busy stk) (ptrEnv p ns) ys)
      (yvar "q_ptr") (.lit (word p)) 1 := Eval.at_local rfl
  have hm := h.access.active h.storage hy p hp
  obtain ⟨x,hx,hval⟩ := hm.atExpr he (nat_word (by unfold Writes.Word at hw; omega))
  exact ⟨x,ys,hy,hq,⟨hval,hb⟩,
    (hspill.cons (assign_new hl hx (by decide))).mono (by decide)⟩

theorem read_byte (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    {ds : List Nat} (hf : Fetched g ix (j :: ds)) (vy top : Value) (dep : Nat) (flag : Bool) :
    Eval c (state l g vy ix dep top flag ns xs)
      (yop .byte [ylit 0,yop .mload [yvar "q_pc"]]) (.lit (word j)) 3 := by
  have hi : ix < g.program.len := by have := hf.fits; rw [List.length_cons] at this; omega
  exact Eval.arith .byte (Eval.imm _ (by decide)) (h.chipAt hr hn.pc hi)
    (h.code.opcode h.access.region hf)

theorem push_public (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hf : Fetched g ix [qMemInstanceEval]) (he : g.program.memUsage.instanceEval = true)
    (ht : Constants l table) (hp : pn l.memory.instanceEvalMptr ∈ B.addresses)
    (vy : Value) :
    Pushed l g c vy top ix 1 ns xs stk
      (readToken ++ [tokenSwitch g.program table tokenNames id] ++ readPtr g.program)
      (form (.load (0,pn l.memory.instanceEvalMptr))) := by
  let addr := pn l.memory.instanceEvalMptr
  let tok := ("q_token",Value.lit (word qMemInstanceEval))
  have hi : quiet (tok :: ns) := hn.more _ rfl
  have hb := Exec.letVal (read_byte h hn hr hf vy top (depth stk) (busy stk)) "q_token"
  have hc := advance_pc (l := l) (c := c) (g := g) (vy := vy) (top := top)
    (ix := ix) (dep := depth stk) (flag := busy stk) (xs := xs) hi 1
  let u := atOp l g vy (ix+1) top stk (tok :: ns) xs
  have hm := Exec.letVal (Eval.literal (c := c) (s := u) 0) "q_ptr"
  have hv : Exec c (atOp l g vy (ix+1) top stk (ptrEnv 0 (tok :: ns)) xs)
      (.stmt (tokenSwitch g.program table tokenNames id))
      (atOp l g vy (ix+1) top stk (ptrEnv addr (tok :: ns)) xs) 5 :=
    public_switch (s := atOp l g vy (ix+1) top stk (ptrEnv 0 (tok :: ns)) xs) ht he rfl rfl rfl
  obtain ⟨x,ys,hy,hq,hx,hw⟩ := read_pointer h hi hr hs hd hp vy (ix+1)
  have hh := hb.cons (hc.cons (hm.cons (hv.cons hw)))
  refine ⟨x,ys,hy,hq,hx,?_⟩
  exact (state_scope (es := [("q_ptr",.lit (word addr)),tok]) (ns := ns) hh rfl).mono
    (by decide)

#assert_axioms quiet.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms quiet.ptrEnv [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_pointer [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_byte [propext, Classical.choice, Quot.sound] native []
#assert_axioms push_public [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

