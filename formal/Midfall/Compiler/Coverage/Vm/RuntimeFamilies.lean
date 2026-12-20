import Midfall.Compiler.Coverage.Vm.RuntimeGates

/-! Permutation and lookup callbacks consume exactly the corresponding native terms. Empty families have neither an opcode nor a store. -/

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

def tag (xs : List Vm.Term) (op : Arithmetic.Op) :=
  if xs.length > 0 then [op] else []

def callbackCode (O : Output) :=
  tag O.permutation.toList .permutation ++ tag O.lookup.toList .lookup

def callbacks (O : Output) := O.permutation.toList ++ O.lookup.toList

structure Families (B : Bindings) (parts : QuotientIdentityParts) (O : Output) : Prop where
  perm : Family B O.permutation.toList
  lookup : Family B O.lookup.toList
  trash : Family B O.trash.toList
  np : parts.permutation.length = O.permutation.size
  nl : parts.lookup.length = O.lookup.size
  nt : parts.trash.length = O.trash.size

theorem Families.markers {m : ConstraintSystemMeta} (h : Families B parts O)
    (he : Qvm.Emit.Exact m parts) (g : PlannedQuotient) (n : Nat) :
    Arithmetic.program g.plan.selectorFold n (Qvm.Emit.markers m) = callbackCode O := by
  have hp : 0 < m.numPermutationZs ↔ 0 < O.permutation.size := by
    rw [he.permutation,← List.length_pos_iff,h.np]
  have hl : 0 < m.numLookups ↔ 0 < O.lookup.size := by
    rw [he.lookup,← List.length_pos_iff,h.nl]
  simp only [Qvm.Emit.markers,callbackCode,tag,Array.length_toList,gt_iff_lt,hp,hl]
  split_ifs <;> rfl

theorem permuted (h : Host l g B c table)
    (hs : Core l g xs M A) (ht : Family B terms)
    (he : replies.permutation = stores l terms)
    (hf : Here g ix (tag terms .permutation))
    (ctx : PartialCtx) (vy top : Value) :
    ∃ ys, Core l g ys (accumulate l M terms) A ∧
      Walking c ctx g.program replies table (atOp l g vy ix top [] [] xs)
        (tag terms .permutation)
        (atOp l g vy (ix+width (tag terms .permutation)) top [] [] ys) := by
  by_cases hp : 0 < terms.length
  · rw [tag,ite_eq_left hp] at hf ⊢
    exact permutation_walk h hf hs ht hp he ctx vy top
  · have : terms = [] := List.length_eq_zero_iff.mp (by omega)
    subst terms
    exact ⟨xs,hs,Walking.nil⟩

theorem looked_up (h : Host l g B c table)
    (hs : Core l g xs M A) (ht : Family B terms)
    (he : replies.lookup = stores l terms)
    (hf : Here g ix (tag terms .lookup))
    (ctx : PartialCtx) (vy top : Value) :
    ∃ ys, Core l g ys (accumulate l M terms) A ∧
      Walking c ctx g.program replies table (atOp l g vy ix top [] [] xs)
        (tag terms .lookup)
        (atOp l g vy (ix+width (tag terms .lookup)) top [] [] ys) := by
  by_cases hp : 0 < terms.length
  · rw [tag,ite_eq_left hp] at hf ⊢
    exact lookup_walk h hf hs ht hp he ctx vy top
  · have : terms = [] := List.length_eq_zero_iff.mp (by omega)
    subst terms
    exact ⟨xs,hs,Walking.nil⟩

theorem callback_walk (h : Host l g B c table)
    (hs : Core l g xs M A) (ht : Families B parts O)
    (hf : Here g ix (callbackCode O))
    (ctx : PartialCtx) (vy top : Value) :
    ∃ ys, Core l g ys (accumulate l M (callbacks O)) A ∧
      Walking c ctx g.program (Syntax.Qvm.replies l O) table (atOp l g vy ix top [] [] xs)
        (callbackCode O) (atOp l g vy (ix+width (callbackCode O)) top [] [] ys) := by
  unfold callbackCode at hf ⊢
  obtain ⟨ws,hs',hw⟩ := permuted (replies := Syntax.Qvm.replies l O) h hs ht.perm
    rfl hf.left ctx vy top
  obtain ⟨ys,hs'',hw'⟩ := looked_up (replies := Syntax.Qvm.replies l O) h hs' ht.lookup
    rfl hf.right ctx vy top
  rw [callbacks,accumulate,List.foldl_append,width_append,← Nat.add_assoc]
  exact ⟨ys,hs'',hw.append hw'⟩

theorem native_split (B : Bindings) (rows : Direct.Gates) (O : Output) :
    nativeRows B.input rows O =
      gates B rows ++ mainRows (callbacks O) ++ mainRows O.trash.toList := by
  simp only [nativeRows,gates,Output.terms,Array.toList_append,List.map_append,
    callbacks,mainRows,List.append_assoc]

theorem native_total (l : Vm.Plan) (B : Bindings) (rows : Direct.Gates) (O : Output) :
    total l none (nativeRows B.input rows O) =
      accumulate l (accumulate l (total l none (gates B rows)) (callbacks O)) O.trash.toList := by
  rw [native_split,total_main,total_main]

#assert_axioms Families.markers [propext, Classical.choice, Quot.sound] native []
#assert_axioms permuted [propext, Classical.choice, Quot.sound] native []
#assert_axioms looked_up [propext, Classical.choice, Quot.sound] native []
#assert_axioms callback_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_total [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

