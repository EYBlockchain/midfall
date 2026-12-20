import Midfall.Compiler.Coverage.Flow.PcsSimSafe

/-! All array writes preserve the live inputs and the earlier arrays still needed by later stages. -/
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

theorem Geometry.arrays (h : Geometry z l out bs)
    (hl : Walkers.baseAddr l ≤ p)
    (hu : p+n ≤ Evaluations.addr l + evalSize out) :
    (∀ ⦃q m⦄, Live z q m → Outside q m p n) ∧
    Outside p n (Evaluations.tableBase l) (Evaluations.capacity out bs) ∧
    Outside p n (Fused.baseAddr l) (msmSize l bs) ∧ Outside p n (Opening.scratch l) 192 := by
  obtain ⟨hr,_,_,_,ha⟩ := h.windows
  rw [h.table,h.final,h.inverse]
  have := first_early z
  have := h.start
  have := h.theta
  unfold Outside
  refine ⟨?_,by omega,by omega,by omega⟩
  intro q m hx
  unfold Live at hx
  omega

theorem Geometry.rotation_away (h : Geometry z l out bs) :
    (∀ ⦃q m⦄, Live z q m → Outside q m (Walkers.baseAddr l) (width out)) ∧
    Outside (Walkers.baseAddr l) (width out) (Powers.addr l) (powersSize bs) ∧
    Evaluations.Unchanged l out bs (Walkers.baseAddr l) (width out) := by
  have h₁ := h.windows.powers
  have h₂ := h.windows.evals
  have ha := h.arrays (p := Walkers.baseAddr l) (n := width out) le_rfl (by omega)
  exact ⟨ha.1,.inl h₁,ha.2.1,.inl (by omega)⟩

theorem Geometry.powers_away (h : Geometry z l out bs) :
    (∀ ⦃q m⦄, Live z q m → Outside q m (Powers.addr l) (powersSize bs)) ∧
    Evaluations.Unchanged l out bs (Powers.addr l) (powersSize bs) ∧
    Outside (Powers.addr l) (powersSize bs) (Opening.scratch l) 192 ∧
    Outside (Powers.addr l) (powersSize bs) (Interpolation.addr l) 32 ∧
    Outside (Powers.addr l) (powersSize bs) (Fused.baseAddr l) (msmSize l bs) := by
  have h₀ := h.windows.rot
  have h₁ := h.windows.powers
  have h₂ := h.windows.evals
  have ha := h.arrays (p := Powers.addr l) (n := powersSize bs) (by omega) (by omega)
  refine ⟨ha.1,⟨ha.2.1,.inl h₂⟩,ha.2.2.2,.inr ?_,ha.2.2.1⟩
  rw [Interpolation.addr,h.addrs.fEval,pn_offset]
  omega

theorem Geometry.evals_away (h : Geometry z l out bs) :
    (∀ ⦃q m⦄, Live z q m → Evaluations.Unchanged l out bs q m) ∧
    Outside (Evaluations.addr l) (evalSize out)
      (Evaluations.tableBase l) (Evaluations.capacity out bs) ∧
    Outside (Evaluations.addr l) (evalSize out) (Opening.scratch l) 192 := by
  have h₁ := h.windows.powers
  have h₂ := h.windows.evals
  have ha := h.arrays (p := Evaluations.addr l) (n := evalSize out) (by omega) le_rfl
  refine ⟨?_,ha.2.1,ha.2.2.2⟩
  intro q m hx
  exact ⟨hx.above h.table.ge,ha.1 hx⟩

#assert_axioms Geometry.arrays [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.rotation_away [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.powers_away [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.evals_away [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

