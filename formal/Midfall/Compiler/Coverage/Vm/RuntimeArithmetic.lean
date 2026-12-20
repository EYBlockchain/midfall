import Midfall.Compiler.Coverage.Vm.RuntimeToken
import Midfall.Compiler.Coverage.Vm.RuntimeDecode

/-! Local execution rules for bounded machine words and arithmetic control decisions. -/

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

namespace Eval

theorem cast (h : Eval c s e x d) (he : x = y) : Eval c s e y d := he ▸ h

theorem imm (ix : Nat) (hd : 1 ≤ d) : Eval c s (ylit ix) (.lit (word ix)) d :=
  (literal _).mono hd

theorem var (h : get i s.vars = some x) (hd : 1 ≤ d) :
    Eval c s (yvar i) x d := (at_local h).mono hd

theorem loadNat (h : Eval c s e (.lit (word ix)) d) (hi : ix < 2^256)
    (hr : read c.fields c.fixed s.writes ix = some x) :
    Eval c s (yop .mload [e]) x (d+1) :=
  load h (by rw [nat_word hi]; exact hr)

theorem arith (f : Vm.Execution.Arithmetic) {p q r : U256}
    (ha : Eval c s a (.lit p) d) (hb : Eval c s b (.lit q) d)
    (he : f.word p q = r) :
    Eval c s (yop f.encode [a,b]) (.lit r) (d+1) :=
  (concrete f ha hb).cast (congrArg Value.lit he)

theorem addNat (ha : Eval c s a (.lit (word ix)) d) (hb : Eval c s b (.lit (word j)) d) :
    Eval c s (yop .add [a,b]) (.lit (word (ix+j))) (d+1) :=
  arith .add ha hb (add _ _)

theorem subtract (ha : Eval c s a (.lit (word (ix+j))) d) (hb : Eval c s b (.lit (word j)) d) :
    Eval c s (yop .sub [a,b]) (.lit (word ix)) (d+1) :=
  arith .sub ha hb (sub _ _)

theorem wordOffset (ha : Eval c s a (.lit (word ix)) d) (hd : 1 ≤ d := by omega) :
    Eval c s (yop .shl [ylit 5,a]) (.lit (word (32*ix))) (d+1) :=
  arith .shl (imm _ hd) ha (scale ix)

theorem less (ha : Eval c s a (.lit (word ix)) d) (hb : Eval c s b (.lit (word j)) d)
    (hlt : ix < j) (hh : j < 2^256) :
    Eval c s (yop .lt [a,b]) (.lit 1) (d+1) :=
  arith .lt ha hb ((ult (hlt.trans hh) hh).trans (ite_eq_left hlt))

theorem greaterOff (ha : Eval c s a (.lit (word ix)) d) (hb : Eval c s b (.lit (word j)) d)
    (hle : ix ≤ j) (hh : j < 2^256) :
    Eval c s (yop .gt [a,b]) (.lit 0) (d+1) :=
  arith .gt ha hb ((ult hh (hle.trans_lt hh)).trans (ite_eq_right (not_lt.mpr hle)))

theorem lessOff (ha : Eval c s a (.lit (word ix)) d) (hb : Eval c s b (.lit (word ix)) d) :
    Eval c s (yop .lt [a,b]) (.lit 0) (d+1) := by
  refine arith .lt ha hb ?_
  simp [Vm.Execution.Arithmetic.word,b2w,BitVec.ult_iff_toNat_lt]

theorem eqOn {x : U256} (ha : Eval c s a (.lit x) d) (hb : Eval c s b (.lit x) d) :
    Eval c s (yop .eq [a,b]) (.lit 1) (d+1) := by
  refine arith .eq ha hb ?_
  simp [Vm.Execution.Arithmetic.word,b2w]

theorem eqOff (ha : Eval c s a (.lit (word ix)) d) (hb : Eval c s b (.lit (word j)) d)
    (hlt : j < ix) (hh : ix < 2^256) :
    Eval c s (yop .eq [a,b]) (.lit 0) (d+1) :=
  arith .eq ha hb ((Interpret.compare hh (hlt.trans hh)).trans (ite_eq_right (Nat.ne_of_gt hlt)))

theorem nonzero (ha : Eval c s a (.lit 1) d) :
    Eval c s (yop .iszero [a]) (.lit 0) (d+1) := ha.iszero

theorem sameXor {x : U256} (ha : Eval c s a (.lit x) d) (hb : Eval c s b (.lit x) d) :
    Eval c s (yop .xor [a,b]) (.lit 0) (d+1) := by
  refine arith .xor ha hb ?_
  simp [Vm.Execution.Arithmetic.word]

end Eval

namespace Exec

theorem unit : Exec c s (.stmt (.block [])) s 2 :=
  same nil rfl rfl

theorem iter (h : Eval c s e (.lit 1) d) {v : Machine} {d₁ d₂ : Nat}
    (hb : Exec c s (.stmt (.block block)) t d₁)
    (hp : Exec c t (.stmt (.block post)) u d₂)
    (hr : Exec c u (.loop e post block) v k)
    (h₁ : d ≤ k := by omega) (h₂ : d₁ ≤ k := by omega) (h₃ : d₂ ≤ k := by omega) :
    Exec c s (.loop e post block) v (k+1) :=
  iterate (h.mono h₁) (by decide) (hb.mono h₂) (hp.mono h₃) hr

theorem restore_length {vs vs' : Locals} {raw : List (String × Value)}
    (h : Exec c s (.stmts block) ⟨raw ++ vs',ys⟩ d) (hn : Pow.nonshadow block = true)
    (hh : s.vars.length = vs.length) (hl : vs'.length = vs.length) :
    Exec c s (.stmt (.block block)) ⟨vs',ys⟩ (d+1) := by
  have hp := h.scope hn
  simpa only [popScope,restore,List.length_append,hh,hl,Nat.add_sub_cancel,List.drop_left] using hp

end Exec

#assert_axioms Eval.cast [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.imm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.var [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.loadNat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.arith [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.addNat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.subtract [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.wordOffset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.less [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.greaterOff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.lessOff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.eqOn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.eqOff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.sameXor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.unit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.iter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.restore_length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

