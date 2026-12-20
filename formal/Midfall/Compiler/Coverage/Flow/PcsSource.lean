import Midfall.Compiler.Coverage.Flow.PcsAddresses

/-! Symbolic addresses and verifier queries tied to the allocated PCS source rows. -/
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
open Opening (Collector)
open Pcs (ref go)
variable {src : PcsQuerySource} {d : Data}

structure Frame (v : Key) (n a : Nat) (cs : Array Nat) (k : Nat)
    (cfg : VerifierMemoryLayoutConfig) (l : Vm.Plan) : Prop
    extends Assembler v n a cs k cfg l where
  fixed : l.vk.fixedComms.length = (schedule v a cs).fixed
  permutation : l.vk.permutationComms.length = (schedule v a cs).columns.length

theorem Frame.form (h : Frame v n a cs k cfg l) : Pcs.Form (schedule v a cs) :=
  Pcs.form h.initial

theorem adjusted (s : Streams) (key : Halo2VerifyingKey) (m : VerifierMemoryLayout) :
    Allocation.result s key (Spill.adjust m) = Allocation.result s key m := rfl

theorem Frame.available (h : Frame v n a cs k cfg l) :
    Pcs.Available (schedule v a cs) l.data := by
  rw [h.allocated,h.origin.memory,adjusted]
  exact h.form.available h.fixed h.permutation n k (ofInput v n a cs k l.vk.len).v cfg

def model (v : Key) (s : Streams) (l : Vm.Plan) (δ : Fr r) :=
  Opening.symbols v l (Bind.binding v s l δ)

def collector (v : Key) (s : Streams) (l : Vm.Plan) (δ : Fr r) :=
  Opening.image v l (model v s l δ)

def evalAddr (l : Vm.Plan) (w : Generator.Word) :=
  (Direct.wordAddress w).getD (resultSlot l)

def value (l : Vm.Plan) (w : Generator.Word) : Fr r := Opening.language l (evalAddr l w)

def base (p : EcPoint) := pn p.base

def comm (k : Pcs.Slot) (p : EcPoint) : Opening.Ref Nat :=
  match k with
  | none => .linear #[] #[] #[]
  | some i => .onePiece i (base p)

def native (v : Key) (l : Vm.Plan) (k : Pcs.Slot) (q : Generator.Query) : Opening.Query Nat :=
  ⟨Pcs.point v q.rotation,Opening.sourceLabel (comm k q.comm),comm k q.comm,value l q.eval⟩

def emit (v : Key) (s : Streams) (l : Vm.Plan) (src : PcsQuerySource) :=
  native v l (ref s src).1 (go s l.data src)

def raw (v : Key) (s : Streams) (l : Vm.Plan) :=
  ((Pcs.ZData.permuted s).map (emit v s l)).toArray

theorem query_eq {q : Generator.Query} (h : queryFromPlan src s.metadata l.data = .ok q) :
    emit v s l src = native v l (ref s src).1 q := by
  unfold emit Pcs.go
  rw [h]; rfl

theorem point_zero (v : Key) : Pcs.point v 0 = 1 := by
  simp [Pcs.point,EvaluationDomain.rotateOmega,Rotation.int,powVartime]

theorem point_rot (v : Key) (rot : Rotation) :
    Pcs.point v rot.int = v.domain.rotateOmega 1 rot := by
  simp only [Pcs.point,EvaluationDomain.rotateOmega]
  rfl

theorem fixed_base (ho : Origin z l cfg) :
    Opening.fixedBase l = z.v + l.vk.constants.length * 32 := by
  rw [Opening.fixedBase,ho.addresses.vk,pn_offset,Nat.mul_comm]

theorem base_map (p n : Nat) : (ecRange p n).map base = Opening.slots p n := by
  rw [ecRange,Opening.slots,List.map_map]
  exact List.map_congr_left (fun _ _ => pn_offset _)

theorem Frame.addrs (h : Frame v n a cs k cfg l) :
    Addresses (schedule v a cs) l.memory (atPlan v n a cs k l).v
      (atPlan v n a cs k l).t (atPlan v n a cs k l).a :=
  h.origin.addresses

theorem Frame.committed (h : Frame v n a cs k cfg l) :
    l.data.committedInstanceComms.map base = ((collector v (schedule v a cs) l δ).committed).toList := by
  rw [h.allocated]; rfl

theorem Frame.advice (h : Frame v n a cs k cfg l) :
    l.data.adviceComms.map base = ((collector v (schedule v a cs) l δ).advice).toList := by
  change l.data.adviceComms.map base = Opening.adviceSlots l
  rw [h.allocated,Flow.advice_points h.addrs,base_map,Opening.adviceSlots,
    advice_indices h.toAssembler,h.addrs.adviceComms,pn_offset]
  rfl

theorem Frame.fixed_eq (h : Frame v n a cs k cfg l) :
    l.data.fixedComms.map base = ((collector v (schedule v a cs) l δ).vk.fixedCommitments).toList := by
  change l.data.fixedComms.map base = Opening.slots _ _
  rw [h.allocated,fixed_points h.addrs,base_map,fixed_base h.origin,
    h.initial.key.domain.wf.fixedCommitmentsMatch]
  rfl

theorem Frame.sigma_eq (h : Frame v n a cs k cfg l) :
    (l.data.permutationComms.map Prod.snd).map base =
      ((collector v (schedule v a cs) l δ).vk.permutation.commitments).toList := by
  change _ = Opening.slots _ _
  rw [h.allocated,sigma_points h.addrs,base_map,Opening.sigmaBase,fixed_base h.origin,
    h.initial.key.domain.wf.fixedCommitmentsMatch,h.initial.key.domain.wf.permutationCommitmentsMatch,
    h.fixed]
  change Opening.slots _ v.cs.permutation.columns.toList.length = _
  rw [Array.length_toList]
  rfl

#assert_axioms Frame.available [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.sigma_eq [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
