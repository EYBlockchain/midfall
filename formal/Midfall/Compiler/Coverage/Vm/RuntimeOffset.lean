import Midfall.Compiler.Coverage.Vm.RuntimePointer

/-! Relative θ-window loads execute exactly the intended indexed field read. -/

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

theorem push_offset (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hf : Fetched g ix (qMemTheta :: four j)) (he : g.program.memUsage.theta = true)
    (hj : j < 4294967296) (ht : Constants l table)
    (hp : pn l.memory.thetaMptr + j ∈ B.addresses) (vy : Value) :
    Pushed l g c vy top ix 5 ns xs stk
      (readOffset ++ [tokenSwitch g.program table offsetNames atOffset] ++ readPtr g.program)
      (form (.load (0,pn l.memory.thetaMptr + j))) := by
  let θ := pn l.memory.thetaMptr
  let w := ("q_word",Value.lit (chip l ix))
  let tok := ("q_token",Value.lit (word qMemTheta))
  let off := ("q_off",Value.lit (word j))
  let more := off :: tok :: w :: ns
  have hi : quiet more := ((hn.more (i := "q_word") w.2 rfl).more
    (i := "q_token") tok.2 rfl).more (i := "q_off") off.2 rfl
  have hx : ix < g.program.len := by
    have := hf.fits
    rw [List.length_cons] at this
    omega
  have hpc := hn.pc (l := l) (g := g) (vy := vy) (ix := ix) (dep := depth stk)
    (top := top) (flag := busy stk) (xs := xs) (c := c)
  have ha := Exec.letVal (h.chipAt hr hpc hx) "q_word"
  have hl : Eval c (atOp l g vy ix top stk (w :: ns) xs)
      (yvar "q_word") (.lit (chip l ix)) 1 := Eval.at_local rfl
  have hb := Exec.letVal (Eval.arith .byte (Eval.literal 0) hl
    (h.code.opcode h.access.region hf)) "q_token"
  have hw : Eval c (atOp l g vy ix top stk (tok :: w :: ns) xs)
      (yvar "q_word") (.lit (chip l ix)) 1 := Eval.at_local rfl
  have hc := Eval.concrete .shr (Eval.literal 216) hw
  have hd' := Exec.letVal (Eval.arith .and hc (Eval.imm 4294967295 (by decide))
    (show Vm.Execution.Arithmetic.and.word
      (Vm.Execution.Arithmetic.shr.word (word 216) (chip l ix))
      (word 4294967295) = word j from
        h.code.offset32 h.access.region hf (by decide +kernel) hj)) "q_off"
  have hstep := advance_pc (l := l) (c := c) (g := g) (vy := vy) (top := top)
    (ix := ix) (dep := depth stk) (flag := busy stk) (xs := xs) hi 5
  let u := atOp l g vy (ix+5) top stk more xs
  have hm := Exec.letVal (Eval.literal (c := c) (s := u) 0) "q_ptr"
  have hv : Exec c (atOp l g vy (ix+5) top stk (ptrEnv 0 more) xs)
      (.stmt (tokenSwitch g.program table offsetNames atOffset))
      (atOp l g vy (ix+5) top stk (ptrEnv (θ+j) more) xs) 6 := by
    let u := atOp l g vy (ix+5) top stk (ptrEnv 0 more) xs
    refine theta_switch (s := u) (p := j) ht he rfl rfl ?_ rfl
    rw [add]
    rfl
  obtain ⟨x,ys,hy,hq,hx,hw⟩ := read_pointer h hi hr hs hd hp vy (ix+5)
  have hh := ha.cons (hb.cons (hd'.cons (hstep.cons (hm.cons (hv.cons hw)))))
  refine ⟨x,ys,hy,hq,hx,?_⟩
  exact (state_scope (es := [("q_ptr",.lit (word (θ+j))),off,tok,w]) (ns := ns) hh rfl).mono
    (by decide)

#assert_axioms push_offset [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

