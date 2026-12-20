import Midfall.Compiler.Coverage.Vm.RuntimePacket

/-! For all ordered, tagged gate rows, symbolic execution of the exact packet stream agrees with the native Horner recurrence. -/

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

def gates (B : Bindings) (rows : Direct.Gates) : Stream :=
  rows.map (fun g => (g.1,gate B.input g.2))

def gateCode (g : PlannedQuotient) (n : Nat) (ts : List QuotientIdentity) :=
  Arithmetic.program g.plan.selectorFold n (regular ts)

theorem program_append (sf : SelectorFoldPlan) (n : Nat) (xs ys : List QuotientProgramItem) :
    Arithmetic.program sf n (xs ++ ys) =
      Arithmetic.program sf n xs ++ Arithmetic.program sf (n + (xs.flatMap constants).length) ys := by
  induction xs generalizing n with
  | nil => simp [Arithmetic.program]
  | cons x xs ih =>
    simp only [List.cons_append,Arithmetic.program,ih,List.flatMap_cons,List.length_append,
      List.append_assoc,Nat.add_assoc]

theorem gates_walk (h : Host l g B c table) (rt : Route l g ids) (hi : ts ⊆ ids)
    (hl : ts.map (lane l) = rows.map Prod.fst)
    (he : ts.map QuotientIdentity.expr = (rows.map Prod.snd).map (tree frame))
    (hf : Here g ix (gateCode g n ts))
    (hp : Placed g.build.consts n ((regular ts).flatMap constants))
    (hd : ∀ e ∈ regular ts, peak e ≤ g.build.maxStack)
    (hu : ∀ r ∈ rows, Operands l B frame r.2)
    (hy : Represents vy (batch l)) (hs : Core l g xs (total l none row) A)
    (ht : Tracks l g A row (ts.map (lane l) ++ ls) (ts.map (lag l ids) ++ gs))
    (ctx : PartialCtx) (a : Replies) (top : Value) :
    ∃ y ys A', Core l g ys (total l none (row ++ gates B rows)) A' ∧
      Tracks l g A' (row ++ gates B rows) ls gs ∧
      Walking c ctx g.program a table (atOp l g vy ix top [] [] xs)
        (gateCode g n ts) (atOp l g vy (ix+width (gateCode g n ts)) y [] [] ys) := by
  induction ts generalizing rows n ix xs A top row with
  | nil =>
    cases rows with
    | nil =>
      simpa only [gates,List.map_nil,List.append_nil] using
        (show ∃ y ys A', Core l g ys (total l none row) A' ∧
           Tracks l g A' row ls gs ∧
           Walking c ctx g.program a table (atOp l g vy ix top [] [] xs)
             (gateCode g n []) (atOp l g vy (ix+width (gateCode g n [])) y [] [] ys)
          from ⟨top,xs,A,hs,ht,Walking.nil⟩)
    | cons r rs => contradiction
  | cons i ts ih =>
    cases rows with
    | nil => contradiction
    | cons r rows =>
      rw [List.cons_subset] at hi
      simp only [List.map_cons,List.cons.injEq] at he hl
      rw [List.forall_mem_cons] at hu
      change ∀ e ∈ QuotientProgramItem.identity i :: regular ts, _ at hd
      rw [List.forall_mem_cons] at hd
      change Placed _ _ (constants (.identity i) ++ (regular ts).flatMap constants) at hp
      change Here g ix (packet g.plan.selectorFold n (.identity i) ++
        gateCode g (n+(constants (.identity i)).length) ts) at hf
      simp only [List.map_cons,List.cons_append] at ht
      obtain ⟨x,ws,C,hs',ht',hw⟩ := packet_walk h rt hi.1 he.1 hf.left hp.left hd.1 hu.1
        hy hs ht ctx a top
      rw [hl.1] at hs' ht'
      obtain ⟨y,ys,A',hs'',ht'',hw'⟩ := ih hi.2 hl.2 he.2 hf.right hp.right hd.2 hu.2 hs' ht' x
      have h₁ : gates B (r :: rows) = (r.1,gate B.input r.2) :: gates B rows := rfl
      have h₂ : gateCode g n (i :: ts) = packet g.plan.selectorFold n (.identity i) ++
          gateCode g (n+(constants (.identity i)).length) ts := rfl
      rw [h₁,List.append_cons,h₂,width_append,← Nat.add_assoc]
      exact ⟨y,ys,A',hs'',ht'',hw.append hw'⟩

theorem peak_lower (ps : List QuotientProgramItem) (k : Nat) :
    k ≤ ps.foldl (fun a p => max a (peak p)) k ∧
    ∀ e ∈ ps, peak e ≤ ps.foldl (fun a p => max a (peak p)) k := by
  induction ps generalizing k with
  | nil => simp
  | cons a ps ih =>
    rw [List.foldl_cons,List.forall_mem_cons]
    obtain ⟨h,h'⟩ := ih (max k (peak a))
    exact ⟨le_trans (le_max_left ..) h,le_trans (le_max_right ..) h,h'⟩

#assert_axioms program_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms gates_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms peak_lower [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

