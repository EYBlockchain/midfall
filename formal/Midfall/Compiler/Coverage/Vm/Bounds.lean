import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Expression

/-! Bound exact arithmetic output, including the full VK constant table, program bytes before packing, and the operand stack. The argument counts actual source terms and one fold per polynomial. It is independent of the allocator's absolute addresses. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}


variable {i : QuotientIdentity} {e : Direct.Expr FrR} {sf : SelectorFoldPlan}

theorem constants_bound (e : QuotientExpr) : (values e).length ≤ e.nodeCount := by
  induction e <;> simp only [values,QuotientExpr.nodeCount,List.length_append,
    List.length_cons,List.length_nil] <;> omega

theorem tree_weight (f : Vm.Frame) (e : Direct.Expr FrR) :
    (tree f e).nodeCount = nodes e := by
  induction e <;> simp_all only [tree,Vm.toExpr,QuotientExpr.nodeCount,nodes]

theorem tree_depth (f : Vm.Frame) (e : Direct.Expr FrR) : stack (tree f e) ≤ depth e := by
  induction e <;> simp only [tree,Vm.toExpr,stack,depth] at * <;> omega

theorem weighted (h : Linked f rows parts) :
    ((parts.gates.map (·.expr.nodeCount))).sum = weightRows rows := by
  have he := congrArg (List.map QuotientExpr.nodeCount) h.expressions
  change _ = List.map _ ((rows.map Prod.snd).map (tree f)) at he
  simp only [List.map_map,Function.comp_def,tree_weight] at he
  rw [he]
  rw [weightRows,List.map_map]
  rfl

theorem byte_bound (op : Arithmetic.Op) : op.bytes.length ≤ 6 := by
  cases op with
  | load p => cases p <;> simp [Arithmetic.Op.bytes,Arithmetic.Op.payload,Arithmetic.four,
      Arithmetic.two]
  | _ => simp [Arithmetic.Op.bytes,Arithmetic.Op.payload,Arithmetic.two]

theorem fold_bound (sf : SelectorFoldPlan) (i : QuotientIdentity) :
    (Arithmetic.fold sf i).bytes.length ≤ 4 := by
  cases h : i.target <;> simp [Arithmetic.fold,h,Arithmetic.Op.bytes,Arithmetic.Op.payload,
    Arithmetic.two]

theorem emit_bound (e : QuotientExpr) (k : Nat) : (bytes (emit k e)).length ≤ 6 * e.nodeCount := by
  induction e generalizing k with
  | const a =>
    simpa only [Arithmetic.emit,bytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      QuotientExpr.nodeCount,Nat.mul_one] using byte_bound (.lit k)
  | mem p =>
    simpa only [Arithmetic.emit,bytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      QuotientExpr.nodeCount,Nat.mul_one] using byte_bound (.load p)
  | neg x ih =>
    have hh := ih k
    simp only [Arithmetic.emit,bytes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,QuotientExpr.nodeCount] at *
    have := byte_bound .neg
    omega
  | add x y ih ik | mul x y ih ik =>
    have hx := ih k
    have hy := ik (k + (values x).length)
    simp only [Arithmetic.emit,bytes,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,QuotientExpr.nodeCount] at *
    have := byte_bound .add
    have := byte_bound .mul
    omega

def norm (gs : List QuotientIdentity) := (gs.map (·.expr.nodeCount)).sum

theorem gate_pool (gs : List QuotientIdentity) :
    ((Trace.regular gs).flatMap constants).length ≤ norm gs := by
  induction gs with
  | nil => rfl
  | cons i gs ih =>
    change ((QuotientProgramItem.identity i :: Trace.regular gs).flatMap constants).length ≤ _
    rw [List.flatMap_cons,List.length_append,constants,norm,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (constants_bound i.expr) ih

theorem marker_pool (a : ConstraintSystemMeta) : (markers a).flatMap constants = [] := by
  rw [markers]; split_ifs <;> rfl

theorem marker_bytes (a : ConstraintSystemMeta) (sf : SelectorFoldPlan) (k : Nat) :
    (bytes (program sf k (markers a))).length ≤ 2 := by
  rw [markers]
  split_ifs <;> simp [program,packet,bytes,Arithmetic.Op.bytes,Arithmetic.Op.payload]

theorem program_bound (gs : List QuotientIdentity) (a : ConstraintSystemMeta)
    (sf : SelectorFoldPlan) (k : Nat) :
    (bytes (program sf k (Trace.regular gs ++ markers a))).length ≤
      6 * norm gs + 4 * gs.length + 2 := by
  induction gs generalizing k with
  | nil => exact marker_bytes a sf k
  | cons i gs ih =>
    have hi := ih (k + (values i.expr).length)
    have he := emit_bound i.expr k
    have hf := fold_bound sf i
    change (bytes (program sf k (.identity i :: (Trace.regular gs ++ markers a)))).length ≤ _
    rw [program,packet,constants,bytes_append,bytes_append,List.length_append,List.length_append,
      List.length_cons]
    have hb : bytes [Arithmetic.fold sf i] = (Arithmetic.fold sf i).bytes := by simp [bytes]
    rw [hb,norm,List.map_cons,List.sum_cons]
    unfold norm at hi
    omega

theorem pool_bound (hr : Stream v f rows) (h : Linked f rows parts)
    (hx : Exact f.meta_ parts) : (build (choice f.meta_ parts)).consts.length ≤ 32768 := by
  change (((choice f.meta_ parts).items).flatMap constants).length ≤ _
  rw [hx.items,List.flatMap_append,marker_pool,List.append_nil]
  exact (gate_pool _).trans ((weighted h).trans_le hr.count)

theorem length_bound (hr : Stream v f rows) (h : Linked f rows parts)
    (hx : Exact f.meta_ parts) :
    (bytes (program (foldPlan parts) 0 (choice f.meta_ parts).items)).length ≤ 197122 := by
  rw [hx.items]
  apply (program_bound ..).trans
  have hb : norm parts.gates ≤ 32768 := (weighted h).trans_le hr.count
  have he := h.sizes.main.2
  omega

theorem marker_type (p : QuotientProgramItem) (hp : p ∈ markers a) :
    p = .nativePermutation ∨ p = .nativeLookup := by
  rw [markers] at hp
  split_ifs at hp <;> simp at hp <;> tauto

theorem peak_bound (hr : Stream v f rows) (h : Linked f rows parts)
    (hx : Exact f.meta_ parts) (p : QuotientProgramItem) (hp : p ∈ (choice f.meta_ parts).items) :
    peak p ≤ 128 := by
  rw [hx.items] at hp
  rcases List.mem_append.mp hp with hg | hm
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    obtain ⟨c,e,he,_,hw⟩ := h.callback hi
    rw [peak,hw]
    exact (tree_depth _ _).trans (hr.stack (c,e) (List.mem_iff_getElem?.mpr ⟨_,he⟩))
  · rcases marker_type _ hm with rfl | rfl <;> exact Nat.zero_le _

theorem peak_fold (ps : List QuotientProgramItem) (k : Nat) (h : k ≤ 128)
    (hp : ∀ p ∈ ps, peak p ≤ 128) :
    ps.foldl (fun n p => max n (peak p)) k ≤ 128 := by
  induction ps generalizing k with
  | nil => exact h
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    exact ih _ (max_le h hp.1) hp.2

theorem stack_bound (hr : Stream v f rows) (h : Linked f rows parts)
    (hx : Exact f.meta_ parts) :
    (build (choice f.meta_ parts)).maxStack ≤ 128 :=
  peak_fold _ _ (Nat.zero_le _) (peak_bound hr h hx)

end Emit

end Qvm

#assert_axioms Qvm.Emit.constants_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.tree_weight [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.tree_depth [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.weighted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.byte_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.fold_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.emit_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.gate_pool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.marker_pool [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.marker_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.program_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.pool_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.length_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.marker_type [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.peak_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.peak_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.stack_bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

