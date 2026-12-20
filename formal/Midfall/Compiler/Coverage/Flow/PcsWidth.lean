import Midfall.Compiler.Coverage.Flow.PcsQueries

/-! Exact native shadow trace, nontrivial groups and zero-point rejection from the wire count. -/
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


open NativeSchedule (key entry Ordered width? count scale)

theorem key_comm (k : Pcs.Slot) (p : EcPoint) : key (comm k p) = k := by
  cases k <;> rfl

theorem entries (v : Key) (h : Pcs.Available s l.data) :
    (raw v s l).toList.map entry = (Pcs.order s).map (Pcs.Scan.convert (Pcs.point v)) := by
  unfold raw Pcs.order
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro src hs
  have hr := (h.links src ((Pcs.ZData.perm s).mem_iff.mp hs)).rot
  simp only [Function.comp_def,entry,emit,native,key_comm,hr,Pcs.Scan.convert]

theorem Frame.sets (h : Frame v n a cs k cfg l) : Opening.nSets l = k := by
  rw [Opening.nSets,h.origin.offsets]; rfl

theorem Frame.count (h : Frame v n a cs k cfg l) :
    NativeSchedule.pointSetCount? v = some k := by
  have hp := ((NativeSchedule.check_iff ..).mp h.native).points
  rw [h.origin.offsets] at hp
  exact hp

theorem Frame.multiple (h : Frame v n a cs k cfg l) :
    ¬((Pcs.references v a cs).map Prod.fst).Nodup := by
  intro h₁
  have he := (Pcs.single_width h.initial h₁).symm.trans h.count
  contradiction

theorem Frame.rejected (h : Frame v n a cs k cfg l) :
    Opening.rejectedAtZero (raw v (schedule v a cs) l) = true := by
  have hc := h.count
  rw [Pcs.native_width h.initial] at hc
  rw [Opening.rejectedAtZero]
  simp only [entries v h.available,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rw [← Pcs.same_trace h.initial]
    exact NativeSchedule.ordered_schedule _ _ _
  · unfold width? at hc
    split at hc
    · contradiction
    · assumption

structure Specs (v : Key) (n a : Nat) (cs : Array Nat) (k : Nat)
    (cfg : VerifierMemoryLayoutConfig) (l : Vm.Plan) : Prop extends Frame v n a cs k cfg l where
  distinct : Pcs.Scan.Distinct ((Pcs.references v a cs).map Prod.snd) (Pcs.point v)

theorem Specs.size (h : Specs v n a cs k cfg l) : k = Pcs.needed (schedule v a cs) :=
  Option.some.inj (h.count.symm.trans ((Pcs.native_exact h.initial h.distinct).mpr h.multiple))

#assert_axioms Frame.rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Specs.size [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
