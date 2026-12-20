import Midfall.Compiler.Coverage.Vm.RuntimeLoop

/-! A sequence of emitted stack instructions evaluated in place within the original Yul loop. -/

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

open Midfall.Generator (qMemTheta qMemInstanceEval)

def Tape (l : Vm.Plan) (g : PlannedQuotient) (c : Context) (table : Source.Table)
    (ctx : PartialCtx) (a : Replies) (vy : Value) (ix : Nat) (xs : Cells) (top : Value)
    (stk : List Formal.Algebra) (ops : List Arithmetic.Op) (next : List Formal.Algebra) : Prop :=
  ∃ x ys, Room l ys ∧ Preserves l xs ys ∧ Stack l ys x next ∧
    Walking c ctx g.program a table (atOp l g vy ix top stk [] xs) ops
      (atOp l g vy (ix + width ops) x next [] ys)

namespace Tape

theorem bind {rest : List Formal.Algebra}
    (h : Tape l g c table ctx replies vy ix xs top stk ops stk')
    (k : ∀ x ys, Room l ys → Stack l ys x stk' →
      Tape l g c table ctx replies vy (ix+width ops) ys x stk' ops' rest) :
    Tape l g c table ctx replies vy ix xs top stk (ops ++ ops') rest := by
  obtain ⟨x,ys,hy,hp,hs,hw⟩ := h
  obtain ⟨z,ws,hz,hq,hr,hv⟩ := k x ys hy hs
  refine ⟨z,ws,hz,hp.trans hq,hr,?_⟩
  rw [width_append,← Nat.add_assoc]
  exact hw.append hv

theorem push {label : YulSemantics.Literal} {raw : Source.Body}
    (h : Host l g B c table) (hr : Room l xs) (hf : Here g ix [op₀])
    (hs : found op₀.code (Syntax.Qvm.arms ctx g.program replies) = some (label,raw))
    (hp : close 61 table armNames raw = block)
    (hv : Pushed l g c vy top (ix+1) op₀.payload.length (opcode op₀) xs stk block α) :
    Tape l g c table ctx replies vy ix xs top stk [op₀] (α :: stk) := by
  obtain ⟨x,ys,hy,hp',hb,hv⟩ := hv
  exact ⟨x,ys,hy,hp',hb,Walking.action h.board hr hf hs hp hv⟩

theorem keep {label : YulSemantics.Literal} {raw : Source.Body}
    (h : Host l g B c table) (hr : Room l xs) (hf : Here g ix [op₀])
    (hs : found op₀.code (Syntax.Qvm.arms ctx g.program replies) = some (label,raw))
    (hp : close 61 table armNames raw = block)
    (hv : ∃ z, Stack l xs z stk' ∧
      Exec c (atOp l g vy (ix+1) top stk (opcode op₀) xs)
        (.stmt (.block block)) (atOp l g vy (ix+1+op₀.payload.length) z stk' (opcode op₀) xs) 64) :
    Tape l g c table ctx replies vy ix xs top stk [op₀] stk' := by
  obtain ⟨x,hb,hv⟩ := hv
  exact ⟨x,xs,hr,.refl,hb,Walking.action h.board hr hf hs hp hv⟩

theorem constant (h : Host l g B c table) (hr : Room l xs)
    (hf : Here g ix [.lit j]) (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    {val : FrR} (he : g.build.consts[j]? = some (frWord val)) :
    Tape l g c table ctx replies vy ix xs top stk [.lit j] (scalar val :: stk) := by
  have ho : g.program.opUsage.pushConst = true := by rw [h.board.addr.usage]; exact hf.enabled
  exact push h hr hf (selectPushConst ho) lit_closed
    (push_constant h.board (quiet_op _) hr hs hd hf.body he vy)

theorem publicInput (h : Host l g B c table) (hr : Room l xs)
    (hf : Here g ix [.load (.token qMemInstanceEval)])
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hp : pn l.memory.instanceEvalMptr ∈ B.addresses) :
    Tape l g c table ctx replies vy ix xs top stk [.load (.token qMemInstanceEval)]
      (form (.load (0,pn l.memory.instanceEvalMptr)) :: stk) := by
  have ho : g.program.opUsage.pushMemToken = true := by rw [h.board.addr.usage]; exact hf.enabled
  have he : g.program.memUsage.instanceEval = true := by
    rw [h.board.addr.tokens]; exact hf.token (j := qMemInstanceEval) rfl
  exact push h hr hf (selectPushMemToken ho) token_closed
    (push_public h.board (quiet_op _) hr hs hd hf.body he h.names hp vy)

theorem theta (h : Host l g B c table) (hr : Room l xs)
    (hf : Here g ix [.load (.tokenOffset qMemTheta j)])
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hj : j < 4294967296) (hp : pn l.memory.thetaMptr + j ∈ B.addresses) :
    Tape l g c table ctx replies vy ix xs top stk [.load (.tokenOffset qMemTheta j)]
      (form (.load (0,pn l.memory.thetaMptr + j)) :: stk) := by
  have ho : g.program.opUsage.pushMemTokenOffset = true := by rw [h.board.addr.usage]; exact hf.enabled
  have he : g.program.memUsage.theta = true := by
    rw [h.board.addr.tokens]; exact hf.token (j := qMemTheta) rfl
  exact push h hr hf (selectPushMemTokenOffset ho) offset_closed
    (push_offset h.board (quiet_op _) hr hs hd hf.body he hj h.names hp vy)

theorem neg (h : Host l g B c table) (hr : Room l xs) (hf : Here g ix [.neg])
    (hs : Stack l xs top (α :: stk)) :
    Tape l g c table ctx replies vy ix xs top (α :: stk) [.neg] (-α :: stk) := by
  have ho : g.program.opUsage.neg = true := by rw [h.board.addr.usage]; exact hf.enabled
  exact keep h hr hf (selectNeg ho) (neg_closed h.names)
    (negate_top (quiet_op _) hs g c vy (ix+1))

theorem add (h : Host l g B c table) (hr : Room l xs) (hf : Here g ix [.add])
    (hs : Stack l xs top (β :: α :: stk)) (hd : stk.length + 2 ≤ g.build.maxStack) :
    Tape l g c table ctx replies vy ix xs top (β :: α :: stk) [.add] ((α+β) :: stk) := by
  have ho : g.program.opUsage.add = true := by rw [h.board.addr.usage]; exact hf.enabled
  exact keep h hr hf (selectAdd ho) (add_closed h.names)
    (reduce_two h.board (quiet_op _) false hs hd vy (ix+1))

theorem mul (h : Host l g B c table) (hr : Room l xs) (hf : Here g ix [.mul])
    (hs : Stack l xs top (β :: α :: stk)) (hd : stk.length + 2 ≤ g.build.maxStack) :
    Tape l g c table ctx replies vy ix xs top (β :: α :: stk) [.mul] ((α*β) :: stk) := by
  have ho : g.program.opUsage.mul = true := by rw [h.board.addr.usage]; exact hf.enabled
  exact keep h hr hf (selectMul ho) (mul_closed h.names)
    (reduce_two h.board (quiet_op _) true hs hd vy (ix+1))

end Tape

#assert_axioms Tape.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.publicInput [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.theta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.mul [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

