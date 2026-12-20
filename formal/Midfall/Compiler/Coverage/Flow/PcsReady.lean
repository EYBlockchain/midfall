import Midfall.Compiler.Coverage.Flow.PcsReadPoint

/-! The compiler-model syntax witness follows from the native metadata and the concrete generator plan. -/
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


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section



open PcsText (Readable)
open Allocation (ZResult LookupResult)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry}
  {srcSets out : Generator.IntermediateSets} {e₀ : CommitmentEntry}
  {f : Nat → Allocation.Cell} {w : Allocation.Cell} {R : Allocation.Cell → Prop}

theorem Frame.columns (h : Frame v n a cs k cfg l) :
    Pcs.Render.Columns l.meta_ l.data := by
  rw [h.origin.metadata,h.allocated]
  exact Pcs.columns v a cs l.vk l.memory k

theorem Frame.pairScratch (h : Frame v n a cs k cfg l) :
    l.memory.pcsPairingScratchMptr = 4096 := by rw [h.origin.memory]; rfl

theorem Specs.ready (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs) :
    PcsText.Ready l.meta_ l.data l.memory out bs := by
  refine ⟨hp,⟨hp.small,h.columns,?_,?_⟩,?_,?_,h.wordReadable hp,h.readablePoints hp⟩
  · intro c hc
    apply h.commitmentReadable
    unfold commitments
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))))))
  · rw [h.origin.scratch.pcsFinal]; exact h.tmpBound
  · rw [h.origin.scratch.pcsSource]; exact h.tmpBound
  · rw [h.pairScratch]; decide

theorem Specs.pcsPrinted (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs)
    (tr : Bool) :
    ∃ text,
      computations l.meta_ l.data l.memory tr false = .ok text ∧
      List.Forall₂ Syntax.Pcs.Printed text (PcsCode.blocks l.meta_ l.data l.memory out bs tr) :=
  ⟨_,Pcs.Render.total hp h.columns l.memory tr,(h.ready hp).printed tr⟩

#assert_axioms Specs.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Specs.pcsPrinted [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
