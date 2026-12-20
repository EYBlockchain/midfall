import Midfall.Compiler.Coverage.Flow.PcsSimLive

/-! Lookups in the actual initial heap, allowing any tail, hence also the three accumulator markers. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open PlanNew (pn)
open Permissions (boundary)
open Opening (Context wordAt unitPoint Point Row)
open Pcs.Render (rotations powerCount)
open PcsProof (atPlan Specs Frame)
open Vm.Execution (selectorSlot resultSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {l : Vm.Plan} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {ctx : Context} {s t u : State}
    {v : Key} {n a k i j p q m : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {z : Site} {o : CertOut}
    {δ : Fr r} {pro : Opening.Program}
    {α β γ : Opening.Heap} {P Q : Point} {rows : List Row}
    {es : List CommitmentEntry} {c : CommitmentEntry} {wd : Generator.Word}
    {rs : List Int} {r' : Int}


open PcsProof (model evalAddr scalar)
open Opening (slots)
open PairInputs (pi generator)
open Layout (atOffset)

variable {tail : Opening.Heap} {cell : Opening.Cell} {xs : List Nat} {f : Nat → Opening.Cell}
def startCells (l : Vm.Plan) : Opening.Heap :=
  [(Opening.header l .g2Base,.keep 256),(Opening.header l .negSG2Base,.keep 256),
   (Interpolation.ptr l,.word (.lit (tag l.proofLayout.qEvalCptr)))]

def scalarCell (p : Nat) : Opening.Cell := .word (.field (Opening.wordAt p))
def pointCell (p : Nat) : Opening.Cell := .point (unitPoint p)
def entries (xs : List Nat) (f : Nat → Opening.Cell) : Opening.Heap :=
  xs.map (fun p => (p,f p))

def startHeap (v : Key) (o : CertOut) (a : Nat) (chunks : Array Nat)
    (δ : Fr r) (tail : Opening.Heap) :=
  Opening.initial v o (model v (schedule v a chunks) o.out.plan δ) ++ tail

theorem startHeap_eq :
    startHeap v o a chunks δ tail =
      startCells o.out.plan ++ entries (Opening.scalarInputs v o) scalarCell ++
        entries (Opening.pointInputs v o.out.plan
          (model v (schedule v a chunks) o.out.plan δ)) pointCell ++ tail := rfl

theorem entry_hit (hp : p ∈ xs) :
    (entries xs f).lookup p = some (f p) := by
  apply lookup_eq
  · exact List.mem_map.mpr ⟨_,hp,rfl⟩
  · rintro a b hb rfl
    obtain ⟨_,_,he⟩ := List.mem_map.mp hb
    cases he; rfl

theorem entry_miss (hp : p ∉ xs) :
    (entries xs f).lookup p = none := by
  apply List.lookup_eq_none_iff.mpr
  intro u hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  exact bne_iff_ne.mpr (fun he => hp (he.symm ▸ hq))

theorem start_miss (h : Geometry z l out bs) (hp : ¬ Special z p) :
    (startCells l).lookup p = none := by
  have he : Opening.header l .g2Base = z.v+480 := by
    rw [Opening.header,h.addrs.vk,pn_offset]; rfl
  have hf : Opening.header l .negSG2Base = z.v+736 := by
    rw [Opening.header,h.addrs.vk,pn_offset]; rfl
  apply List.lookup_eq_none_iff.mpr
  intro y hy
  simp only [startCells,Interpolation.ptr,he,hf,h.addrs.qEvalCptr,pn_offset,
    List.mem_cons,List.not_mem_nil,or_false] at hy
  unfold Special at hp
  rcases hy with rfl|rfl|rfl <;> simp only [bne_iff_ne] <;> omega

theorem start_hit (hh : (startCells o.out.plan).lookup p = some cell) :
    (startHeap v o a chunks δ tail).lookup p = some cell := by
  rw [startHeap_eq,List.lookup_append,List.lookup_append,List.lookup_append,hh]
  rfl

#assert_axioms startHeap_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry_hit [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry_miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_hit [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
