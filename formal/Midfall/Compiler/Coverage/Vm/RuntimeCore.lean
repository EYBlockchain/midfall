import Midfall.Compiler.Coverage.Vm.RuntimeExpression

/-! Disjoint live accumulators, protected power table, and exact symbolic write footprints. -/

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

def Powers (l : Vm.Plan) (ws : Cells) (n : Nat) :=
  ∀ i, 0 < i → i ≤ n → Written ws (powerAt l i) (batch l ^ i)

def Buckets (l : Vm.Plan) (ws : Cells) (n : Nat) (A : Nat → Formal.Algebra) :=
  ∀ i < n, Written ws (bucket l i) (A i)

structure Core (l : Vm.Plan) (g : PlannedQuotient) (ws : Cells)
    (M : Formal.Algebra) (A : Nat → Formal.Algebra) : Prop where
  room : Room l ws
  main : Written ws (mainSlot l) M
  buckets : Buckets l ws l.sortedSimple.length A
  powers : Powers l ws g.program.selectorMaxPower

def replace (A : Nat → Formal.Algebra) (i : Nat) (v : Formal.Algebra) :=
  fun j : Nat => if j = i then v else A j

variable {M M' : Formal.Algebra}

namespace Core

theorem frame (h : Core l g xs M A) (board : Board l g B c)
    (hr : Room l ys) (hp : Preserves l xs ys) : Core l g ys M A := by
  have ht := board.stateBound
  refine ⟨hr,hp.written h.main (by omega),?_,?_⟩
  · intro i hi
    have := board.bucketBefore hi
    exact hp.written (h.buckets _ hi) (by omega)
  · intro i hi hx
    have := board.powerBefore hx hi
    exact hp.written (h.powers _ hi hx) (by omega)

theorem putMain (h : Core l g xs M A) (board : Board l g B c) (he : form X = M') :
    Core l g ((mainSlot l,X) :: xs) M' A := by
  refine ⟨h.room.push board.allowMain,Written.push he,?_,?_⟩
  · intro i hi
    have := board.bucketBefore hi
    exact (h.buckets _ hi).frame (by omega)
  · intro i hi hx
    exact (h.powers _ hi hx).frame (by unfold powerAt; omega)

theorem putSelector (h : Core l g xs M A) (board : Board l g B c)
    (hj : j < l.sortedSimple.length) (he : form X = α) :
    Core l g ((bucket l j,X) :: xs) M (replace A j α) := by
  have := board.bucketBefore hj
  refine ⟨h.room.push (board.allowBucket hj),h.main.frame (by omega),?_,?_⟩
  · intro i hi
    rw [replace]
    by_cases heq : i = j
    · rw [ite_eq_left heq,heq]
      exact Written.push he
    · rw [ite_eq_right heq]
      exact (h.buckets _ hi).frame (by unfold bucket; omega)
  · intro i hi hx
    exact (h.powers _ hi hx).frame (by unfold powerAt; omega)

theorem mainAt (h : Core l g s.writes M A) (board : Board l g B c) :
    Computes c s (yop .mload [ylit g.program.evalNumerMptr]) M 2 := by
  rw [board.addr.eval]
  exact h.main.read.expr (by have := board.main.1.2; omega)

theorem bucketAt (h : Core l g s.writes M A) (board : Board l g B c)
    (hj : j < l.sortedSimple.length) (he : Eval c s e (.lit (word (bucket l j))) d) :
    Computes c s (yop .mload [e]) (A j) (d+1) :=
  (h.buckets _ hj).read.atExpr he (nat_word (by have := (board.selector hj).1.2; omega))

theorem powerAtExpr (h : Core l g s.writes M A) (board : Board l g B c)
    (hj : j ≤ g.program.selectorMaxPower) (hj' : 0 < j)
    (he : Eval c s e (.lit (word (powerAt l j))) d) :
    Computes c s (yop .mload [e]) (batch l ^ j) (d+1) :=
  (h.powers _ hj' hj).read.atExpr he (nat_word (by have := (board.power hj hj').1.2; omega))

theorem writeMain (h : Core l g s.writes M A) (board : Board l g B c)
    (hc : Computes c s e M' d) (hd : 1 ≤ d := by decide) :
    ∃ ys, Core l g ys M' A ∧ Exec c s
      (.stmt (yexpr (yop .mstore [ylit g.program.evalNumerMptr,e]))) ⟨s.vars,ys⟩ (d+1) := by
  rw [board.addr.eval]
  obtain ⟨_,he,hw⟩ := hc.put hd board.main.2 board.main.1.2
  exact ⟨_,h.putMain board he,hw⟩

theorem writeSelector (h : Core l g s.writes M A) (board : Board l g B c)
    (hj : j < l.sortedSimple.length) (ha : Eval c s a (.lit (word (bucket l j))) d)
    (hc : Computes c s e α d) :
    ∃ ys, Core l g ys M (replace A j α) ∧ Exec c s
      (.stmt (yexpr (yop .mstore [a,e]))) ⟨s.vars,ys⟩ (d+1) := by
  have hv := board.selector hj
  obtain ⟨_,he,hw⟩ := hc.store ha (nat_word (by have := hv.1.2; omega)) hv.2 hv.1.2
  exact ⟨_,h.putSelector board hj he,hw⟩

end Core

#assert_axioms Core.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.putMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.putSelector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.mainAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.bucketAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.powerAtExpr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.writeMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Core.writeSelector [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

