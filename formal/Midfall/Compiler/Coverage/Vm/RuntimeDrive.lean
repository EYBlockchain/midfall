import Midfall.Compiler.Coverage.Vm.RuntimeScript

/-! Execute the complete Yul switch-loop from reset through the last marker, with depth bounded by the number of encoded bytes. -/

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

open Midfall.CheckedGenerator.Arithmetic (constants)
open Qvm.Trace (regular)
open Midfall.Generator (SelectorFoldPlan)

variable {vk : Key}

theorem op_count (ops : List Arithmetic.Op) : ops.length ≤ width ops := by
  induction ops with
  | nil => exact le_rfl
  | cons a xs ih =>
    change _ ≤ width ([a] ++ xs)
    rw [width_append,width_one,List.length_cons]
    omega

theorem Route.no_columns (h : Route l g ids) (hb : Board l g B c)
    (hn : l.sortedSimple.length = 0) : g.program.selectorMaxPower = 0 := by
  rw [hb.addr.power,h.schedule]
  have hh : Qvm.Selector.gaps ids l.sortedSimple.length = List.replicate ids.length none := by
    unfold Qvm.Selector.gaps
    apply List.eq_replicate_iff.mpr
    refine ⟨List.length_map _, ?_⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    cases he : i.target with
    | main => simp [Qvm.Selector.gap,he]
    | selector j =>
      have := h.dense.valid i hi j (by simp [Qvm.Selector.slot,he])
      omega
  have hh' : (List.replicate ids.length (none : Option Nat)).filterMap id = [] := by
    simp
  rw [Qvm.Selector.plan]
  change Qvm.Selector.extent ((Qvm.Selector.gaps _ _).filterMap id ++ _) = _
  rw [hh,hh',hn]
  rfl

noncomputable def endValue (l : Vm.Plan) (B : Bindings) (rows : Direct.Gates) (O : Output) :=
  accumulate l (total l none (gates B rows)) (callbacks O)

structure Driven (l : Vm.Plan) (g : PlannedQuotient) (B : Bindings) (O : Output)
    (rows : Direct.Gates) (xs : Cells) (A : Nat → Formal.Algebra) : Prop where
  core : Core l g xs (endValue l B rows O) A
  final : Tracks l g A (nativeRows B.input rows O) [] []

theorem Script.walk (h : Script vk l g frame B O rows parts) (hb : Host l g B c table)
    (hy : Represents vy (batch l)) (hs : Core l g xs 0 (fun _ => 0))
    (ctx : PartialCtx) (top : Value) :
    ∃ y ys A, Driven l g B O rows ys A ∧
      Walking c ctx g.program (Syntax.Qvm.replies l O) table
        (atOp l g vy 0 top [] [] xs) (instructions g)
        (atOp l g vy g.program.len y [] [] ys) := by
  have hf := h.bytes
  rw [h.code] at hf
  have hi : parts.gates ⊆ parts.allIdentities := by
    rw [Script.split]
    exact List.subset_append_left _ _
  obtain ⟨x,ws,C,hc,ht,hw⟩ := gates_walk hb h.route hi h.labels h.expressions
    hf.left h.pool h.limit h.operands hy (by rw [total_nil]; exact hs)
    h.start ctx (Syntax.Qvm.replies l O) top
  obtain ⟨ys,hs',hw'⟩ := callback_walk hb hc h.native hf.right ctx vy x
  have hz : Walking c ctx g.program (Syntax.Qvm.replies l O) table
      (atOp l g vy 0 top [] [] xs) (gateCode g 0 parts.gates ++ callbackCode O)
      (atOp l g vy (0 + Interpret.width (gateCode g 0 parts.gates) +
        Interpret.width (callbackCode O)) x [] [] ys) := hw.append hw'
  rw [Nat.add_assoc] at hz
  rw [← width_append,← h.code,h.width,Nat.zero_add] at hz
  refine ⟨x,ys,C,⟨hs',?_⟩,hz⟩
  exact Tracks.many (terms := O.terms.toList) (row := gates B rows)
    (by rw [List.append_nil]; exact ht)

theorem Script.drive (h : Script vk l g frame B O rows parts) (hb : Host l g B c table)
    (hy : Represents vy (batch l)) (hs : Core l g xs 0 (fun _ => 0))
    (ctx : PartialCtx) (top : Value) :
    ∃ y ys A, Driven l g B O rows ys A ∧
      Exec c (atOp l g vy 0 top [] [] xs)
        (.stmt (running ctx g.program (Syntax.Qvm.replies l O) table))
        (atOp l g vy g.program.len y [] [] ys) (g.program.len+1001) := by
  obtain ⟨x,ws,C,hc,hw⟩ := h.walk hb hy hs ctx top
  have hh := Exec.loop Exec.nil rfl hw.done
  have hi := op_count (instructions g)
  rw [h.width] at hi
  exact ⟨x,ws,C,hc,hh.mono (by omega)⟩

#assert_axioms op_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Route.no_columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.drive [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

