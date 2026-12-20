import Midfall.Compiler.Coverage.Flow.AccessBudgetWalk
import Midfall.Compiler.Coverage.Flow.AccessBudgetEval
import Midfall.Compiler.Coverage.Flow.AccessBudgetInterpolation
import Midfall.Compiler.Coverage.Flow.AccessBudgetFinal

/-! A uniform 36-bit bound includes both scopes, the 4096-unit analysis overhead and every emitted PCS region. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Coverage.Syntax.Budget (count)

namespace PcsBudget

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {α β : Type} {d n i j k p q : Nat} {xs : List α} {ys : List β}
    {m : ConstraintSystemMeta} {dat : Data} {w : VerifierMemoryLayout}
    {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {l : Vm.Plan} {rs ps : List Int} {es : List CommitmentEntry} {c : CommitmentEntry}

def packed (blocks : List Body) := count 63 (blocks.map YulSemantics.Stmt.block)

theorem packed_cons (b : Body) (bs : List Body) :
    packed (b::bs) = 1 + count 62 b + packed bs := by
  rw [packed,List.map_cons,Budget.cons]
  rfl

theorem packed_append (a b : List Body) :
    packed (a ++ b) = packed a + packed b := by
  simp only [packed,List.map_append,Budget.append]

theorem packed_cost {blocks : List Body} (h : ∀ b ∈ blocks, count 62 b ≤ n) :
    packed blocks ≤ blocks.length * (1+n) := by
  induction blocks with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl 0
  | cons b bs ih =>
    rw [packed_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)))
      (Nat.add_le_add_left (h _ List.mem_cons_self) 1)

theorem evaluations (h : PcsText.Ready m dat w z bs) :
    packed (PcsText.slots z w.pcsQEvalSourceTableMptr bs) ≤ 2000 * 5000001 := by
  apply (packed_cost (n := 5000000) (fun _ hb => slot h hb)).trans
  rw [PcsText.slots,List.length_map,enumLen]
  exact Nat.mul_le_mul_right _ (groups h)

theorem blocks (hr : PcsText.Ready m dat w z bs)
    (hw : ∀ x ∈ Pcs.Render.rotations z, PcsProof.Small x) :
    4096 + (1 + packed (PcsCode.blocks m dat w z bs true)) ≤ 2^36 := by
  rw [PcsCode.blocks,packed_append,packed_append]
  simp only [packed_cons,pair,show packed [] = 0 by rfl]
  have hw' := walk hw
  have hp := powers (Pcs.Render.powerCount bs) true
  have he := evaluations hr
  have hi := interpolation hr.planned.indexed
  have hf := final hr
  omega

theorem total {cs : Source.Table} (hc : Syntax.Typing.Supply Syntax.Typing.common cs)
    (hr : PcsText.Ready l.meta_ l.data l.memory z bs)
    (hw : ∀ x ∈ Pcs.Render.rotations z, PcsProof.Small x)
    (hb : ∀ b ∈ PcsSim.code l z bs,
      Syntax.Typing.region 62 Syntax.Typing.common Syntax.Typing.main b = true) :
    4096 + count 64 (PcsSim.body cs l z bs) ≤ 2^36 := by
  rw [PcsSim.body,Syntax.Typing.mapSeq_eq hc (by decide +kernel) (Syntax.Typing.pcs hb),
    mapped,Budget.block]
  exact blocks hr hw

#assert_axioms packed_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms packed_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms packed_cost [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluations [propext, Classical.choice, Quot.sound] native []
#assert_axioms blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms total [propext, Classical.choice, Quot.sound] native []
end PcsBudget

end Midfall.CheckedGenerator.Coverage.Flow
