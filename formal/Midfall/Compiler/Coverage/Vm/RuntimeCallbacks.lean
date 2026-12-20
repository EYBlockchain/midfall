import Midfall.Compiler.Coverage.Vm.RuntimeSelector
import Midfall.Compiler.Coverage.Vm.RuntimeBody

/-! The typed permutation, lookup and trash stores execute one ordered Horner step each. -/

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

variable {terms : List Vm.Term}

noncomputable def accumulate (l : Vm.Plan) (M : Formal.Algebra) (ts : List Vm.Term) :=
  ts.foldl (fun u x => u * batch l + form x) M

def stores (l : Vm.Plan) (ts : List Vm.Term) : List Write :=
  ts.map (Callback.horner (mainSlot l) (ySlot l))

def Short (B : Bindings) (ts : List Vm.Term) : Prop :=
  ∀ x ∈ ts, Writes.Good B 400 x

structure Family (B : Bindings) (ts : List Vm.Term) : Prop where
  shape : Short B ts
  bound : ts.length ≤ 560

theorem store_one (h : Board l g B c) (hs : Core l g xs M A)
    (hx : Writes.Good B 400 X) (vs : Locals) :
    ∃ ys, Core l g ys (M * batch l + form X) A ∧
      Exec c ⟨vs,xs⟩ (.stmt (Callback.horner (mainSlot l) (ySlot l) X).emit) ⟨vs,ys⟩ 402 := by
  let σ : Machine := ⟨vs,xs⟩
  have ha := hs.main.read.expr (c := c) (s := σ) (by have := h.main.1.2; omega)
  have hy := (h.access.challenge h.storage hs.room).expr (s := σ)
    (by have := h.storage.batch.1.2; omega)
  have hx' := (h.access.active h.storage hs.room).compute (s := σ) hx
  have hm := (ha.times hy (prime (by decide))).mono (k := 400) (by decide)
  obtain ⟨_,hv,he⟩ := (hm.plus hx' (prime (by decide))).put (by decide) h.main.2 h.main.1.2
  exact ⟨_,hs.putMain h hv,he⟩

theorem store_all (h : Board l g B c) (hs : Core l g xs M A)
    (ht : Short B terms) (vs : Locals) :
    ∃ ys, Core l g ys (accumulate l M terms) A ∧
      Exec c ⟨vs,xs⟩ (.stmts ((stores l terms).map Write.emit)) ⟨vs,ys⟩
        (terms.length+402) := by
  induction terms generalizing xs M with
  | nil => exact ⟨_,hs,Exec.nil.mono (by decide)⟩
  | cons a ts ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp ht
    obtain ⟨ws,hx,hfirst⟩ := store_one h hs ha vs
    obtain ⟨ys,hy,hrest⟩ := ih hx ht
    exact ⟨ys,hy,(hfirst.cons hrest).mono (by rw [List.length_cons]; omega)⟩

theorem boundary_off (h : Board l g B c) (hn : quiet ns) :
    Eval c (state l g vy ix 0 top false ns xs)
      (yop .or [yvar "q_has_top",yop .xor [yvar "q_sp",ylit g.program.stackMptr]])
      (.lit 0) 3 := by
  rw [h.addr.stack]
  exact Eval.arith .or (hn.hasTop.mono (k := 2) (by decide))
    (hn.sp.sameXor (Eval.literal _)) rfl

theorem store_action (h : Board l g B c) (hn : quiet ns) (hs : Core l g xs M A)
    (ht : Family B terms) (vy top : Value) (ix : Nat) :
    ∃ ys, Core l g ys (accumulate l M terms) A ∧
      Exec c (state l g vy ix 0 top false ns xs)
        (.stmt (.block (Syntax.Qvm.respond g.program (stores l terms))))
        (state l g vy ix 0 top false ns ys) 980 := by
  let σ := state l g vy ix 0 top false ns xs
  obtain ⟨ys,hout,hw⟩ := store_all h hs ht.shape σ.vars
  have hg := Exec.skip (boundary_off (vy := vy) (ix := ix) (top := top) (xs := xs) h hn) fail
  have hp : Pow.nonshadow (Syntax.Qvm.respond g.program (stores l terms)) = true :=
    no_shadow _
  exact ⟨ys,hout,((hg.cons hw).same hp rfl).mono (by have := ht.bound; omega)⟩

theorem permutation_walk (h : Host l g B c table) (hf : Here g ix [.permutation])
    (hs : Core l g xs M A) (ht : Family B terms) (hp : 0 < terms.length)
    (he : replies.permutation = stores l terms) (ctx : PartialCtx) (vy top : Value) :
    ∃ ys, Core l g ys (accumulate l M terms) A ∧
      Walking c ctx g.program replies table (atOp l g vy ix top [] [] xs) [.permutation]
        (atOp l g vy (ix+width [.permutation]) top [] [] ys) := by
  have ho : g.program.opUsage.nativePermutation = true := by
    rw [h.board.addr.usage]; exact hf.enabled
  have hn : 0 < replies.permutation.length := by rw [he,stores,List.length_map]; exact hp
  obtain ⟨ys,hout,hw⟩ := store_action h.board (quiet_op .permutation) hs ht vy top (ix+1)
  have ha := selectNativePermutation (ctx := ctx) ho hn
  rw [he] at ha
  exact ⟨ys,hout,Walking.action (stk := []) (stk' := []) h.board hs.room hf ha
    (callback_closed _) hw⟩

theorem lookup_walk (h : Host l g B c table) (hf : Here g ix [.lookup])
    (hs : Core l g xs M A) (ht : Family B terms) (hp : 0 < terms.length)
    (he : replies.lookup = stores l terms) (ctx : PartialCtx) (vy top : Value) :
    ∃ ys, Core l g ys (accumulate l M terms) A ∧
      Walking c ctx g.program replies table (atOp l g vy ix top [] [] xs) [.lookup]
        (atOp l g vy (ix+width [.lookup]) top [] [] ys) := by
  have ho : g.program.opUsage.nativeLookup = true := by
    rw [h.board.addr.usage]; exact hf.enabled
  have hn : 0 < replies.lookup.length := by rw [he,stores,List.length_map]; exact hp
  obtain ⟨ys,hout,hw⟩ := store_action h.board (quiet_op .lookup) hs ht vy top (ix+1)
  have ha := selectNativeLookup (ctx := ctx) ho hn
  rw [he] at ha
  exact ⟨ys,hout,Walking.action (stk := []) (stk' := []) h.board hs.room hf ha
    (callback_closed _) hw⟩

#assert_axioms store_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms store_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms boundary_off [propext, Classical.choice, Quot.sound] native []
#assert_axioms store_action [propext, Classical.choice, Quot.sound] native []
#assert_axioms permutation_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_walk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

