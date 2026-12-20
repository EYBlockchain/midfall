import Midfall.Compiler.Coverage.Vm.RuntimeFamilies

/-! Relate checked physical packets, native identities and delayed selector schedules, including every trailing unselected row. -/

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

structure Script (vk : Key) (l : Vm.Plan) (g : PlannedQuotient) (frame : Vm.Frame)
    (B : Bindings) (O : Output) (rows : Direct.Gates) (parts : QuotientIdentityParts) : Prop where
  identity : g.plan = Qvm.Emit.choice frame.meta_ parts
  build : g.build = Arithmetic.build g.plan
  columns : l.sortedSimple = parts.sortedSimple
  evidence : Qvm.Emit.Evidence vk frame rows parts
  operands : ∀ r ∈ rows, Operands l B frame r.2
  native : Families B parts O
  bytes : Here g 0 (instructions g)
  width : width (instructions g) = g.program.len

namespace Script

theorem route (h : Script vk l g frame B O rows parts) : Route l g parts.allIdentities := by
  have hs := h.evidence.linked.sizes
  exact ⟨by rw [h.columns]; exact hs.dense,
    by rw [h.columns]; exact hs.unique,by rw [h.identity,h.columns]; rfl⟩

theorem items (h : Script vk l g frame B O rows parts) :
    g.plan.items = regular parts.gates ++ Qvm.Emit.markers frame.meta_ := by
  rw [h.identity]
  exact h.evidence.exact.items

theorem code (h : Script vk l g frame B O rows parts) :
    instructions g = gateCode g 0 parts.gates ++ callbackCode O := by
  rw [instructions,h.items,program_append,h.native.markers h.evidence.exact]
  rfl

theorem pool (h : Script vk l g frame B O rows parts) :
    Placed g.build.consts 0 ((regular parts.gates).flatMap constants) := by
  have he : g.build.consts = _ := congrArg (·.consts) h.build
  change _ = g.plan.items.flatMap constants at he
  rw [h.items,List.flatMap_append] at he
  rw [he]
  exact (Placed.all _).left

theorem limit (h : Script vk l g frame B O rows parts) :
    ∀ e ∈ regular parts.gates, peak e ≤ g.build.maxStack := by
  intro e he
  rw [h.build]
  exact (peak_lower g.plan.items 0).2 e (by rw [h.items]; exact List.mem_append_left _ he)

theorem labels (h : Script vk l g frame B O rows parts) :
    parts.gates.map (lane l) = rows.map Prod.fst := by
  unfold lane
  rw [h.columns]
  exact h.evidence.linked.labels

theorem expressions (h : Script vk l g frame B O rows parts) :
    parts.gates.map QuotientIdentity.expr = (rows.map Prod.snd).map (tree frame) :=
  h.evidence.linked.expressions

def extra (parts : QuotientIdentityParts) := parts.permutation ++ parts.lookup ++ parts.trash

theorem split (parts : QuotientIdentityParts) :
    parts.allIdentities = parts.gates ++ extra parts := by
  rw [extra,QuotientIdentityParts.allIdentities]
  simp only [List.append_assoc]

theorem extra_none (h : Script vk l g frame B O rows parts) :
    (extra parts).map (lane l) = List.replicate O.terms.toList.length none := by
  unfold lane
  rw [h.columns,Output.terms,Array.length_toList,Array.size_append,Array.size_append,
    ← h.native.np,← h.native.nl,← h.native.nt]
  exact h.evidence.linked.rest

theorem no_gaps (h : Script vk l g frame B O rows parts) :
    (extra parts).map (lag l parts.allIdentities) = List.replicate O.terms.toList.length none := by
  rw [← h.extra_none]
  apply List.map_congr_left
  intro i hi
  have hi' : i ∈ parts.allIdentities := by rw [split]; exact List.mem_append_right _ hi
  have hz : lane l i = none := by
    have ht := List.mem_map_of_mem (f := lane l) hi
    rw [h.extra_none] at ht
    exact (List.mem_replicate.mp ht).2
  have hh := h.route.dense.named hi'
  change (lane l i).isSome = _ at hh
  rw [hz] at hh
  rw [hz]
  cases he : i.target with
  | main => simp [lag,Qvm.Selector.gap,he]
  | selector c => simp [Qvm.Selector.slot,he] at hh

theorem start (h : Script vk l g frame B O rows parts) :
    Tracks l g (fun _ => 0) []
      (parts.gates.map (lane l) ++ List.replicate O.terms.toList.length none)
      (parts.gates.map (lag l parts.allIdentities) ++ List.replicate O.terms.toList.length none) := by
  have hh := Tracks.start h.route.dense h.route.nodup h.route.schedule
  rw [h.route.schedule] at hh
  change Tracks _ _ _ _ (parts.allIdentities.map (lane l))
    (parts.allIdentities.map (lag l parts.allIdentities)) at hh
  rw [← h.extra_none,← List.map_append,← (h.no_gaps.trans h.extra_none.symm),
    ← List.map_append,← split]
  exact hh

end Script

#assert_axioms Script.route [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.code [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.pool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.limit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.expressions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.extra_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.no_gaps [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

