import Midfall.Compiler.Coverage.Vm.RuntimeSpill

/-! A pushed scalar or input replaces the register top after preserving the previous stack. -/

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

open Midfall.CheckedGenerator.Arithmetic (two four)

def Pushed (l : Vm.Plan) (g : PlannedQuotient) (c : Context) (vy top : Value)
    (ix n : Nat) (ns : Locals) (xs : Cells) (stk : List Formal.Algebra)
    (code : Source.Body) (α : Formal.Algebra) : Prop :=
  ∃ x ys, Room l ys ∧ Preserves l xs ys ∧ Stack l ys x (α :: stk) ∧
    Exec c (atOp l g vy ix top stk ns xs) (.stmt (.block code))
      (atOp l g vy (ix+n) x (α :: stk) ns ys) 64

theorem quiet.qconst (h : quiet ns) (j : Nat) :
    quiet (("qconst",.lit (word j)) :: ns) := Bool.and_eq_true_iff.mpr ⟨rfl,h⟩

theorem load_cell (h : Board l g B c) (hr : Room l xs)
    {a : FrR} (he : g.build.consts[j]? = some (frWord a))
    (hval : get "qconst" ns = some (.lit (word j)))
    (hn : quiet ns) (vy top : Value) (ix dep : Nat) (flag : Bool) :
    Computes c (state l g vy ix dep top flag ns xs)
      (yop .mload [yop .add [yvar "q_const_mptr",yop .shl [ylit 5,yvar "qconst"]]])
      (scalar a) 4 := by
  have hj := (List.getElem?_eq_some_iff.mp he).choose
  have hv := h.access.constantAt h.storage hr hj (h.code.constant he)
  have hp : pool l + 32*j < 2^256 := by
    rw [add_coeff]
    have := h.access.region.word hj
    have := h.storage.first
    have := h.storage.batch.1.2
    omega
  have hx : get "qconst" (state l g vy ix dep top flag ns xs).vars = some (.lit (word j)) := by
    induction ns with
    | nil => contradiction
    | cons b ns ih =>
      obtain ⟨name,x⟩ := b
      rw [Vm.Execution.get] at hval
      change get "qconst" ((name,x) :: _) = _
      rw [Vm.Execution.get]
      split <;> rename_i hn'
      · rwa [ite_eq_left hn'] at hval
      · exact ih (by rwa [ite_eq_right hn'] at hval) (Bool.and_eq_true_iff.mp hn).2
  exact hv.atExpr (Eval.addNat (hn.consts.mono (k := 2) (by decide))
    ((Eval.at_local hx).wordOffset)) (nat_word hp)

theorem push_constant (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hf : Fetched g ix (two j)) {a : FrR} (he : g.build.consts[j]? = some (frWord a))
    (vy : Value) :
    Pushed l g c vy top ix 2 ns xs stk (loadK g.program) (scalar a) := by
  let locals : Locals := [("qconst",.lit (word j))] ++ ns
  have hj := (List.getElem?_eq_some_iff.mp he).choose
  have hz : ix < g.program.len := by have ht := hf.fits; simp [two] at ht; omega
  have hpc := hn.pc (l := l) (g := g) (vy := vy) (ix := ix) (dep := depth stk)
    (top := top) (flag := busy stk) (xs := xs) (c := c)
  have ha := Eval.arith .shr (Eval.imm 240 (by decide)) (h.chipAt hr hpc hz)
    (show Vm.Execution.Arithmetic.shr.word (word 240) (chip l ix) = word j from
      h.code.index h.access.region hf)
  have hstart := Exec.letVal ha "qconst"
  have hq : Eval c (atOp l g vy ix top stk locals xs) (yvar "qconst") (.lit (word j)) 1 :=
    Eval.at_local rfl
  have hh : g.program.guards.constMax < 2^256 := by
    rw [h.addr.constMax]
    have := h.access.region.word hj
    have := h.storage.first
    have := h.storage.batch.1.2
    have hm := h.access.region.word (j := g.build.consts.length-1) (by omega)
    unfold coeff at hm
    omega
  have hg := Exec.skip (hq.greaterOff (Eval.literal _) (by rw [h.addr.constMax]; omega) hh) fail
  have hl : quiet locals := hn.qconst _
  obtain ⟨ys,hy,hp,hb,hspill⟩ := push_spill h hl hr hs hd vy ix
  obtain ⟨x,hx,hval⟩ := load_cell h hy he rfl hl vy top ix stk.length (busy stk)
  have hnew := assign_new hl hx (by decide)
  have hlast := advance_pc (ix := ix) (c := c) (l := l) (g := g) (vy := vy)
    (dep := stk.length) (top := x) (flag := true) (xs := ys) hl 2
  have hrun := hstart.cons (hg.cons (hspill.cons (hnew.append hlast.single)))
  refine ⟨x,ys,hy,hp,⟨hval,hb⟩,?_⟩
  exact (state_scope (es := [("qconst",.lit (word j))]) (ns := ns) hrun rfl).mono (by decide)

#assert_axioms quiet.qconst [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms push_constant [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

