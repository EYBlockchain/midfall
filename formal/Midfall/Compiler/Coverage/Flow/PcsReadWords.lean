import Midfall.Compiler.Coverage.Flow.PcsReadOrigin
import Midfall.Compiler.Coverage.Pcs.Complete

/-! Every emitted scalar read is a bounded numeric memory cell or the named quotient result. -/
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

open Layout (atOffset)

theorem numericCell (h : Direct.wordAddress w = some p) : w = Generator.Word.fromPtr (atOffset p) := by
  rcases w with ⟨⟨loc,v⟩⟩
  cases loc <;> cases v <;> simp only [Direct.wordAddress,Generator.Word.loc] at h
  case memory.integer x =>
    split at h
    · cases h
      rw [show x = (x.toNat : Int) by omega]
      simp only [Int.toNat_natCast]; rfl
    · contradiction
  all_goals contradiction

def qWord := Generator.Word.fromPtr (ptrMemory (valueFromStr "QUOTIENT_EVAL_MPTR"))

def CellAt (v : Key) (l : Vm.Plan) (w : Allocation.Cell) : Prop :=
  w = qWord ∨ ∃ p ∈ Weights.spills v l, w = Generator.Word.fromPtr (atOffset p)

theorem Frame.cellDomain (h : Frame v n a cs k cfg l) : CellDomain (CellAt v l) l.data := by
  rw [h.allocated]
  refine allocatedDomain _ _ _ ?_ (.inl rfl)
  intro j hj
  refine .inr ⟨Bind.ptr l.memory j,?_,numericCell (Bind.cell_addr (Bind.located h.origin) _)⟩
  rw [Weights.spills,h.evals]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr hj,rfl⟩

theorem Frame.edgeBound (h : Frame v n a cs k cfg l) :
    (atPlan v n a cs k l).edge < 2^201 := by
  have hh := selector_limit h.toAssembler
  change selBase (atPlan v n a cs k l).s _ < _ at hh
  unfold Site.edge
  unfold selBase alignUp at hh
  omega

theorem Frame.tmpBound (h : Frame v n a cs k cfg l) :
    tmpBase (schedule v a cs) (atPlan v n a cs k l).a ≤ 2^240 := by
  have hh := selector_limit h.toAssembler
  have hs : (schedule v a cs).simple ≤ 128 := h.initial.key.selectors.trans h.initial.dimensions.fixed
  unfold tmpBase alignUp
  omega

theorem Frame.cellReadable (h : Frame v n a cs k cfg l) (hw : CellAt v l w) :
    Readable w.ptr.value := by
  rcases hw with rfl|⟨p,hp,rfl⟩
  · exact .named (x := "QUOTIENT_EVAL_MPTR") (by decide +kernel) (by decide +kernel)
  · have ha := (spill_ptr h.origin h.evals hp).2
    have hb := h.edgeBound
    unfold Site.edge at hb
    unfold atPlan at hb
    exact .number (n := p) (by omega)

theorem Specs.cell (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs)
    (he : e₀ ∈ out.commitments) (hw : w ∈ e₀.evals) : CellAt v l w := by
  obtain ⟨u,hu,rfl⟩ := (h.originates hp e₀ he).2 _ hw
  exact h.reads h.cellDomain hu

theorem Specs.wordReadable (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs) :
    PcsText.Accessible out :=
  fun _ he _ hw => h.cellReadable (h.cell hp he hw)

#assert_axioms Specs.wordReadable [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
