import Midfall.Compiler.Coverage.Vm.RuntimeTracks

/-! The quotient packet’s trailing fold advances either the main Horner accumulator or the selected sparse lane identified by the native row. -/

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

structure Route (l : Vm.Plan) (g : PlannedQuotient) (ids : List QuotientIdentity) : Prop where
  dense : Qvm.Selector.Dense ids l.sortedSimple.length
  nodup : l.sortedSimple.Nodup
  schedule : g.plan.selectorFold = Qvm.Selector.plan ids l.sortedSimple.length

def lane (l : Vm.Plan) (i : QuotientIdentity) : Bucket :=
  Qvm.Selector.name l.sortedSimple (Qvm.Selector.slot i)

def lag (l : Vm.Plan) (ids : List QuotientIdentity) (i : QuotientIdentity) : Option Nat :=
  Qvm.Selector.gap ids l.sortedSimple.length i

theorem fold_walk (h : Host l g B c table) (rt : Route l g ids)
    (hi : idn ∈ ids)
    (hf : Here g ix [fold g.plan.selectorFold idn])
    (hy : Represents vy (batch l)) (hs : Core l g xs (total l none row) A)
    (hv : Represents top (form X))
    (ht : Tracks l g A row (lane l idn :: ls) (lag l ids idn :: gs))
    (ctx : PartialCtx) (a : Replies) :
    ∃ ys A', Core l g ys (total l none (row ++ [(lane l idn,X)])) A' ∧
      Tracks l g A' (row ++ [(lane l idn,X)]) ls gs ∧
      Walking c ctx g.program a table (atOp l g vy ix top [form X] [] xs)
        [fold g.plan.selectorFold idn]
        (atOp l g vy (ix+width [fold g.plan.selectorFold idn]) top [] [] ys) := by
  cases he : idn.target with
  | main =>
    have h₁ : lane l idn = none := by simp [lane,Qvm.Selector.name,Qvm.Selector.slot,he]
    have h₂ : fold g.plan.selectorFold idn = .main := by simp [fold,he]
    rw [h₂] at hf
    rw [h₁] at ht
    rw [h₁,h₂,total_one,ite_eq_left rfl]
    obtain ⟨ys,hs',hw⟩ := main_walk h hf hy hs hv ctx a
    exact ⟨ys,_,hs',ht.main X,hw⟩
  | selector j =>
    have hj : Qvm.Selector.slot idn = some j := by simp [Qvm.Selector.slot,he]
    have hj' := rt.dense.valid _ hi j hj
    obtain ⟨k,hk,_⟩ := rt.dense.has_gap hi hj
    have hg : lag l ids idn = some k := by simp [lag,Qvm.Selector.gap,he,hk]
    have hb : k ≤ g.program.selectorMaxPower := by
      rw [h.board.addr.power,rt.schedule]
      exact Qvm.Selector.gap_le (g := some k) (List.mem_map.mpr ⟨idn,hi,hg⟩)
    have hl : lane l idn = some l.sortedSimple[j] := by
      simp [lane,hj,Qvm.Selector.name,hj']
    have hf' : fold g.plan.selectorFold idn = .selector j k := by
      rw [fold,he,rt.schedule]
      change Arithmetic.Op.selector j _ = _
      rw [rt.dense.gap_for hi]
      change Arithmetic.Op.selector j ((lag l ids idn).getD 0) = _
      rw [hg]; rfl
    rw [hf'] at hf
    rw [hl,hg] at ht
    rw [hl,hf',total_one,ite_eq_right (by simp),add_zero]
    obtain ⟨ys,hs',hw⟩ := selector_walk h hf hy hs hv hj' hb ctx a
    exact ⟨ys,_,hs',ht.selector rt.nodup (List.getElem?_eq_getElem hj') X,hw⟩

theorem packet_walk (h : Host l g B c table) (rt : Route l g ids) (hi : idn ∈ ids)
    (he : idn.expr = tree frame expr)
    (hf : Here g ix (packet g.plan.selectorFold n (.identity idn)))
    (hp : Placed g.build.consts n (values idn.expr)) (hd : stack idn.expr ≤ g.build.maxStack)
    (hu : Operands l B frame expr)
    (hy : Represents vy (batch l)) (hs : Core l g xs (total l none row) A)
    (ht : Tracks l g A row (lane l idn :: ls) (lag l ids idn :: gs))
    (ctx : PartialCtx) (a : Replies) (top : Value) :
    ∃ y ys A', Core l g ys (total l none (row ++ [(lane l idn,gate B.input expr)])) A' ∧
      Tracks l g A' (row ++ [(lane l idn,gate B.input expr)]) ls gs ∧
      Walking c ctx g.program a table (atOp l g vy ix top [] [] xs)
        (packet g.plan.selectorFold n (.identity idn))
        (atOp l g vy (ix+width (packet g.plan.selectorFold n (.identity idn))) y [] [] ys) := by
  rw [packet] at hf ⊢
  rw [he] at hf hp hd ⊢
  obtain ⟨x,ws,hr,hp',hst,hw⟩ := Tape.expression (ctx := ctx) (replies := a)
    (vy := vy) (top := top) (stk := []) h hs.room trivial hf.left hp
      (by rw [List.length_nil,Nat.zero_add]; exact hd) hu
  obtain ⟨ys,A',hs',ht',hw'⟩ := fold_walk h rt hi hf.right hy (hs.frame h.board hr hp')
    hst.1 ht ctx a
  rw [width_append,← Nat.add_assoc]
  exact ⟨x,ys,A',hs',ht',hw.append hw'⟩

#assert_axioms fold_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms packet_walk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

