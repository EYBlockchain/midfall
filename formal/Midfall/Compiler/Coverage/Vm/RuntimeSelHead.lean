import Midfall.Compiler.Coverage.Vm.RuntimeMain

/-! Three-byte selector payload decoding, guards, and register update. -/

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

open Midfall.CheckedGenerator.Arithmetic (two)

def payloadValue (j k : Nat) := Value.lit (word (j*65536+k))

def selectEnv (j k : Nat) (ns : Locals) : Locals :=
  ("q_sel_gap",.lit (word k)) :: ("q_sel_idx",.lit (word j)) ::
    ("q_selector_payload",payloadValue j k) :: ns

theorem quiet.select (h : quiet ns) (j k : Nat) : quiet (selectEnv j k ns) :=
  ((h.more (i := "q_selector_payload") _ rfl).more (i := "q_sel_idx") _ rfl).more _ rfl

theorem read_selector (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    (hf : Fetched g ix (j :: two k)) (hj : j < l.sortedSimple.length)
    (hk : k ≤ g.program.selectorMaxPower) (vy top : Value) :
    Exec c (state l g vy ix 0 top true ns xs) (.stmts (selectorHeader g.program))
      (state l g vy (ix+3) 0 top true (selectEnv j k ns) xs) 32 := by
  let declared := ("q_selector_payload",payloadValue j k) :: ns
  let selected := ("q_sel_idx",Value.lit (word j)) :: declared
  let locals := selectEnv j k ns
  have hi : quiet declared := hn.more _ rfl
  have hx : ix < g.program.len := by have := hf.fits; rw [List.length_cons] at this; omega
  have hpc := hn.pc (l := l) (g := g) (vy := vy) (ix := ix) (dep := 0)
    (top := top) (flag := true) (xs := xs) (c := c)
  have ha := Eval.arith .shr (Eval.imm 232 (by decide)) (h.chipAt hr hpc hx)
    (show Vm.Execution.Arithmetic.shr.word (word 232) (chip l ix) = word (j*65536+k) from
      h.code.selector h.access.region hf)
  have hb := Exec.letVal ha "q_selector_payload"
  have hc := advance_pc (l := l) (c := c) (g := g) (vy := vy) (top := top)
    (ix := ix) (dep := 0) (flag := true) (xs := xs) hi 3
  have hidx : Eval c (state l g vy (ix+3) 0 top true declared xs)
      (yvar "q_selector_payload") (payloadValue j k) 1 := Eval.at_local rfl
  have hgap : Eval c (state l g vy (ix+3) 0 top true selected xs)
      (yvar "q_selector_payload") (payloadValue j k) 1 := Eval.at_local rfl
  have hj' : j < 256 := by have := h.count; omega
  have hk' : k < 65536 := by have := h.width; omega
  have hd := Exec.letVal (Eval.arith .shr (Eval.literal 16) hidx
    (r := word j) (bucket_index hj' hk')) "q_sel_idx"
  have he := Exec.letVal (Eval.arith .and hgap (Eval.literal 65535)
    (r := word k) (bucket_gap hj' hk')) "q_sel_gap"
  have hslot : Eval c (state l g vy (ix+3) 0 top true locals xs)
      (yvar "q_sel_idx") (.lit (word j)) 1 := Eval.at_local rfl
  have hstep : Eval c (state l g vy (ix+3) 0 top true locals xs)
      (yvar "q_sel_gap") (.lit (word k)) 1 := Eval.at_local rfl
  have hs := Exec.skip ((hslot.less (Eval.literal g.program.guards.numSelectorBuckets)
    (by rw [h.addr.buckets]; exact hj) (by rw [h.addr.buckets]; have := h.count; omega)).nonzero)
    fail
  have ht := Exec.skip (hstep.greaterOff (Eval.literal _) hk (by have := h.width; omega)) fail
  exact (hb.cons (hc.cons (hd.cons (he.cons (hs.cons ht.single))))).mono (by decide)

#assert_axioms quiet.select [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_selector [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

