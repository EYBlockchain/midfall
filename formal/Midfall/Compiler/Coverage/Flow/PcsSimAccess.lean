import Midfall.Compiler.Coverage.Flow.PcsSimComplete

/-! Run the permission engine on the whole inlined production slice at the same fuel as the symbolic checker. -/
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
/-- Access to the exact inlined slice, including both enclosing block levels. The
permission engine may start with any compatible ambient locals and heap. -/
def Permitted (b : Body) : Prop :=
  ∀ {key fs xs}, Access.External key fs → "success" ∈ Access.keys xs →
    "r" ∈ Access.keys xs → ∀ heap, Access.Runs key boundary fs xs heap b
      (Access.Same xs) (4096 + Budget.count 64 b)

theorem Series.permitted {blocks : List Body} (hr : Series cs ctx s blocks t)
    (hs : s.vars = []) (ht : s.table = [])
    (hc : Typing.Supply Typing.common cs)
    (hb : ∀ b ∈ blocks, Typing.region 62 Typing.common Typing.main b = true) :
    Permitted (Inline.inlineContractConstants cs [.block (blocks.map YulSemantics.Stmt.block)]) := by
  rw [Typing.mapSeq_eq hc (by decide +kernel) (Typing.pcs hb)]
  have hw := hr.runs.block (by decide) (n := 4096) (by decide) 64 (by decide)
  intro key fs xs env hv hx heap
  let amb : Ambient := ⟨key,fs,Access.keys xs,env,hv,hx⟩
  have hp : Holds amb s xs heap := ⟨by rw [hs]; exact .nil rfl,by
    rw [ht]; exact fun _ _ he => by cases he⟩
  have hg : (s.pop t).vars = [] := by simp [State.pop,hs]
  exact (Seq.access hw hp).weaken (fun _ _ hy => hy.same hg rfl) (Nat.le_refl _)

include h in
theorem Assembly.permitted :
    Permitted (body cs o.out.plan out bs) := by
  let s : State := { vars := [], heap := startHeap v o a chunks δ [] }
  obtain ⟨_,hr,_,_⟩ := h.series (s := s) (inputs h.specs.toFrame h.geometry) rfl rfl rfl
  intro key fs xs env hx hv heap
  exact hr.permitted rfl rfl h.literals.supply (h.specs.pcsTyped h.planned true) env hx hv heap

#assert_axioms Series.permitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.permitted [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
