import Midfall.Compiler.Coverage.Flow.Program

/-! Scalar checks and point positions coincide with the independently generated wire plan. -/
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

def marks : Slot → List WireSlot
  | .point _ => [.g1]
  | .eval _ | .qeval _ => [.fr]
  | _ => []

def draws (ss : List Slot) := ss.flatMap marks

theorem draw_append (ss ts : List Slot) : draws (ss ++ ts) = draws ss ++ draws ts := by
  simp [draws]

theorem draw_cons (s : Slot) (ss : List Slot) : draws (s::ss) = marks s ++ draws ss := rfl

theorem draw_points (d k : Nat) : draws (pointSlots d k) = List.replicate k .g1 := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [pointSlots,draw_cons,ih,List.replicate_succ]; rfl

theorem draw_groups (a b : Nat) (ns : List Nat) :
    draws (groupSlots a b ns) = List.replicate (helpers ns) .g1 := by
  induction ns generalizing a b with
  | nil => rfl
  | cons k ns ih =>
    have hh : helpers (k::ns) = k+(helpers ns+1) := by simp [helpers]; omega
    rw [groupSlots,draw_append,draw_cons,draw_points,ih,hh,List.replicate_add,List.replicate_succ]
    rfl

theorem draw_fields (d k : Nat) :
    draws (fieldSlots .eval d k) = List.replicate k .fr ∧
    draws (fieldSlots .qeval d k) = List.replicate k .fr := by
  induction k generalizing d with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [fieldSlots,fieldSlots,draw_cons,draw_cons,(ih _).1,(ih _).2,List.replicate_succ]
    exact ⟨rfl,rfl⟩

theorem points_append (xs ys : List Effect) : points (xs ++ ys) = points xs ++ points ys := by
  simp [points]

theorem guards_append (xs ys : List Effect) : guards (xs ++ ys) = guards xs ++ guards ys := by
  simp [guards]

theorem script_draws (tm p n : Nat) (ss : List Slot) :
    points (script tm p n ss) = PointCheck.slotOffsets (draws ss) p ∧
    guards (script tm p n ss) = scalarOffsets (draws ss) p := by
  induction ss generalizing p n with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    rw [script,points_append,guards_append,(ih _ _).1,(ih _ _).2,draw_cons]
    cases s <;> exact ⟨rfl,rfl⟩

theorem public_draws (a : Nat) (ps : List Nat) :
    points (publicWords a ps) = [] ∧ guards (publicWords a ps) = [] := by
  induction ps generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => exact ih (a+32)

theorem pre_draws (tm vk k : Nat) (ps : List Nat) :
    points (preamble tm vk k ps) = [] ∧ guards (preamble tm vk k ps) = ps := by
  simp only [preamble,points_append,guards_append,(public_draws _ _).1,(public_draws _ _).2]
  exact ⟨rfl,by change [] ++ [] ++ (ps ++ []) = ps; simp⟩

namespace Site
variable (z : Site)

theorem prefix_eq :
    (RepackedProofLayoutPlan.fromProofLayout z.offsets).prefixG1Count = z.s.commitments.length := by
  rw [sum_commitmentReadGroups]
  have hh : z.offsets.totalG1Count = z.s.commitments.length + 2 := WirePlan.total_g1 ..
  exact Nat.add_right_cancel (show z.offsets.commitmentG1Count + 2 = _ from hh)

theorem draws_all : draws z.all = (RepackedProofLayoutPlan.fromProofLayout z.offsets).slots := by
  rw [RepackedProofLayoutPlan.slots,z.prefix_eq,
    show (RepackedProofLayoutPlan.fromProofLayout z.offsets).numEvals = z.s.evals.length from rfl,
    show (RepackedProofLayoutPlan.fromProofLayout z.offsets).numPointSets = z.k from rfl,z.count]
  simp only [all,trace,algebra,pcs,draw_append,draw_cons,marks,draw_points,
    draw_groups,(draw_fields _ _).1,(draw_fields _ _).2,List.replicate_add,
    List.append_assoc,List.nil_append,List.cons_append,show draws [] = [] from rfl]

theorem full_draws :
    points z.events = PointCheck.slotOffsets (RepackedProofLayoutPlan.fromProofLayout z.offsets).slots
      z.pc ∧ guards z.events = checks z.offsets z.n ++ z.positions := by
  simp only [events,points_append,guards_append,(pre_draws _ _ _ _).1,(pre_draws _ _ _ _).2,
    scriptAll,(script_draws _ _ _ _).1,(script_draws _ _ _ _).2,z.draws_all,
    show points [.check z.positions] = [] from rfl,
    show guards [.check z.positions] = z.positions from List.append_nil _,
    List.nil_append,List.append_nil,checks,z.stop_eq]
  exact ⟨trivial,rfl⟩

theorem complete {pv : PlanView} (hl : pv.proofLayout = z.offsets) (hi : pv.numInstances = z.n)
    {xs : Vars} (h : Clear xs) (acc : Bool) :
    Parser.complete pv ⟨frame buf z.stop 160 acc z.positions xs,z.events⟩ := by
  have hs := z.full_draws
  simp only [Parser.complete,publicPositions,hl,hi,z.stop_eq,PointCheck.offsets,PointCheck.plan,
    PointCheck.start]
  exact ⟨h.flag,h.fr,hs.1,hs.2⟩

end Site

#assert_axioms Site.complete [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
