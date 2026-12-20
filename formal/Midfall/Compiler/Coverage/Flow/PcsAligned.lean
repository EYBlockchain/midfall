import Midfall.Compiler.Coverage.Flow.PcsMultiple
import Midfall.Compiler.Coverage.Pcs.Sizing

/-! The complete three-pass native partition equals the generator's unsorted intermediate sets. -/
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


variable {out : Generator.IntermediateSets}

def unsorted (v : Key) (l : Vm.Plan) (qs : List Generator.Query)
    (out : Generator.IntermediateSets) : Halo2.IntermediateSets (Fr r) Nat :=
  ((out.commitments.map (encodeCD l qs)).toArray,(out.pointSets.map (pointArray v)).toArray)

structure Aligned (qs : List Generator.Query) (out : Generator.IntermediateSets) : Prop where
  evaluated : constructIntermediateSetsImpl qs = .ok out
  indexed : Pcs.Indexed qs.length out
  entries : (rows qs).mapM (Pcs.entry (Pcs.build (rows qs))) = .ok out.commitments
  tables : Matches qs out.pointSets

theorem Stream.align (h : Stream v l qs) : ∃ out, Aligned qs out := by
  let rs := rows qs
  have hf := Pcs.fits h.unique
  obtain ⟨hg,_,_⟩ := Pcs.table (t := []) rs ⟨by simp⟩ hf.bounded
  obtain ⟨ps,hp,hpl,hr⟩ := Pcs.corresponding hg (Pcs.catalog rs)
  have ok (b : Pcs.Row) (hb : b ∈ rs) :
      ∃ e, Pcs.entry (Pcs.build rs) b = .ok e := by
    obtain ⟨e,he,_⟩ := Pcs.entry_width hf hb
    exact ⟨e,he⟩
  obtain ⟨es,he,_⟩ := Pcs.traverse ok
  have hu : constructIntermediateSetsImpl qs = .ok ⟨es,ps⟩ := by
    rw [Pcs.impl]
    exact consume (Pcs.first_pass h.unique) (consume he (consume hp rfl))
  obtain ⟨z,hz,hi⟩ := Pcs.indexed h.unique
  cases Except.ok.inj (hz.symm.trans hu)
  exact ⟨⟨es,ps⟩,hu,hi,he,⟨hpl,hr⟩⟩

theorem Stream.constructs (h : Stream v l qs) (ha : Aligned qs out) :
    constructIntermediateSets slotEq (qs.map (back v l)).toArray = .ok (unsorted v l qs out) := by
  rw [constructIntermediateSets]
  refine consume h.first ?_
  simp only [h.second]
  refine consume h.third ?_
  rw [h.commitments ha.entries]
  have hr := ha.tables.array v
  unfold readArray at hr
  rw [hr]
  rfl

theorem Specs.nativePartition (h : Specs v n a cs k cfg l)
    (ha : Aligned (runRows (schedule v a cs) l) out) :
    let s := schedule v a cs
    constructIntermediateSets slotEq (raw v s l) = .ok (unsorted v l (runRows s l) out) := by
  intro s
  have he : raw v s l = ((runRows s l).map (back v l)).toArray := by
    rw [← h.converted]
  rw [he]
  exact h.stream.constructs ha

theorem Specs.width (h : Specs v n a cs k cfg l)
    (ha : Aligned (runRows (schedule v a cs) l) out) :
    out.pointSets.length = k :=
  ha.tables.size.trans ((Pcs.projection h.available).trans h.size.symm)

theorem Specs.compilerPartition (h : Specs v n a cs k cfg l)
    (ha : Aligned (runRows (schedule v a cs) l) out) :
    intermediateSets l.meta_ l.data = sortSets out := by
  have hq : queries l.meta_ l.data = .ok ((schedule v a cs).pcs.map (go (schedule v a cs) l.data)) := by
    rw [h.origin.metadata,Midfall.LoweringV3.queries_setNumPointSets]
    exact h.available.answered h.form.unique
  have hd : l.data.dummyEvalWords = [] := by rw [h.allocated]; rfl
  have hu := (h.available.zs.equivalence (h.available.single h.form.unique)).trans ha.evaluated
  simp only [intermediateSets,hq,hd,List.isEmpty_nil,↓reduceIte]
  change (constructIntermediateSetsImpl _ >>= sortSets) = _
  rw [hu]
  rfl

#assert_axioms Specs.nativePartition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Specs.compilerPartition [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
