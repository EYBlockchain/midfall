import Midfall.Compiler.Coverage.Flow.PcsLookupOrder

/-! Every query consumed by the symbolic PCS compiler comes from the actual source plan. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


variable (δ : Fr r)

theorem Frame.proof (h : Frame v n a cs k cfg l) :
    let s := schedule v a cs
    let c := collector v s l δ
    c.proof = .ok ((Pcs.leading s ++ Pcs.swept s (List.range s.sets) ++
      (s.indexed.map Streams.lSources).flatten ++
      (List.range s.trash).map PcsQuerySource.trash).map (emit v s l)) := by
  intro s c
  obtain ⟨adv,inst,ha,hi,hp⟩ := h.leading δ
  have hb : v.cs.blindingFactors = .ok a := (blindCount_iff ..).mp h.initial.dimensions.blind.1
  unfold Opening.Collector.proof Midfall.LoweringV3.perProofQueries
  refine consume ha (consume hi (consume hb (consume (h.z_agrees δ) ?_)))
  change (Except.ok (adv.flatten ++ inst.flatten ++
    ((Pcs.swept s (List.range s.sets)).map (emit v s l)).toArray.toList ++
    ((List.range c.lookup.size).zip c.lookup.toList).flatMap
      (fun x => (x.2.queries v.domain 1 0 x.1).toList) ++
    ((List.range c.trash.size).zip c.trash.toList).flatMap
      (fun x => (x.2.queries 1 0 x.1).toList)) : Except Fault _) = _
  rw [hp,h.lookup δ,h.trash δ,List.map_append,List.map_append,List.map_append]

theorem Frame.queries (h : Frame v n a cs k cfg l) :
    (collector v (schedule v a cs) l δ).queries = .ok (raw v (schedule v a cs) l) := by
  let s := schedule v a cs
  rw [Opening.Collector.queries_eq]
  refine consume (h.proof δ) (consume (h.fixedRows δ) ?_)
  rw [h.sigma δ]
  unfold raw Pcs.ZData.permuted Pcs.trailing
  simp only [List.map_append,List.map_singleton,h.linear,List.append_assoc]
  rfl

#assert_axioms Frame.queries [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
