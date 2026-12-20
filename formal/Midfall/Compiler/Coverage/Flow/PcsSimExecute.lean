import Midfall.Compiler.Coverage.Flow.PcsSimValid

/-! Symbolic execution of the complete emitted PCS body at its own test fuel, including all access checks. -/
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

variable {tail : Opening.Heap} {xs : List Nat} {f : Nat → Opening.Cell}

open PcsProof (Prepared)

attribute [local instance] Pcs.ecTest Pcs.ecLaw
open Fused (setup)
variable {y : Vm.Term} {col : EcPoint}

variable (h : Assembly v n a chunks k cfg o out bs δ pro cs)
def code (l : Vm.Plan) (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) :=
  PcsCode.blocks l.meta_ l.data l.memory out bs true

def body (cs : Source.Table) (l : Vm.Plan) (out : Generator.IntermediateSets)
    (bs : Pcs.Render.Grouping) :=
  Inline.inlineContractConstants cs [.block ((code l out bs).map YulSemantics.Stmt.block)]

include h in
theorem Assembly.series
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (hs : s.vars = []) (ht : s.table = []) (hg : s.guards = []) :
    ∃ t, Series cs (pro.ctx v o.out.plan) s (code o.out.plan out bs) t ∧
      Keeps (atPlan v n a chunks k o.out.plan) s.heap t.heap ∧
      pro.valid v o.out.plan t.heap t.guards = true := by
  have hw := h.geometry
  obtain ⟨t,he,hm⟩ := h.middle hi hs ht
  obtain ⟨u,hr,ho⟩ := Interpolation.run hm.vars hm.sets hm.table hw.f_eval
  have hk := hm.keeps.trans (hw.after_interp ho rfl)
  obtain ⟨w,hf,hu⟩ := Fused.run (h.fused (hi.keep hw hm.keeps) hm.powers ho)
  obtain ⟨P,hp,hq⟩ := h.pair (hi.keep hw hk) hu
  obtain ⟨x,hx,hy⟩ := PairInputs.run (ctx := pro.ctx v o.out.plan) hp
  have ha := (hk.trans (hw.after_fused hu)).trans (hw.after_pair hy)
  refine ⟨x,he.append (hr.cons (hf.cons hx)),ha,h.valid (hi.keep hw ha) ?_ hy hq⟩
  rw [hy.guards,hu.guards,ho.guards,hm.guards,hg,List.nil_append]

include h in
theorem Assembly.execute (tail : Opening.Heap) :
    let b := body cs o.out.plan out bs
    let initial := startHeap v o a chunks δ tail
    (∀ x ∈ code o.out.plan out bs, Access.Pcs (Inline.inlineContractConstants cs x)) ∧
    ∃ final guards, Opening.run (pro.ctx v o.out.plan) (Opening.testFuel b) initial b =
        some (final,guards) ∧
      Keeps (atPlan v n a chunks k o.out.plan) initial final ∧
      pro.valid v o.out.plan final guards = true := by
  intro b initial
  let s : State := { vars := [], heap := initial }
  obtain ⟨t,hr,hk,hv⟩ := h.series (s := s)
    (inputs h.specs.toFrame h.geometry) rfl rfl rfl
  have ht := h.specs.pcsTyped h.planned true
  exact ⟨hr.permissions h.literals.supply ht,
    t.heap,t.guards,hr.run rfl rfl h.literals.supply ht,hk,hv⟩

#assert_axioms Assembly.series [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.execute [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

