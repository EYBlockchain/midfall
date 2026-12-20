import Midfall.Compiler.Coverage.Vm.WideJoint
import Midfall.Compiler.Coverage.Vm.WideTwoLeaf
import Midfall.Compiler.Coverage.SyntaxTwoLeafPinned

/-! All four generated F2 builds satisfy the widened hypotheses at the observed positive input. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

open TwoLeaf (input model sample instances proof calldata)

theorem nontrivial (h : Decider.generate fuel (model t) t = some job) (b : Bool) :
    AccNontrivial (job.render (model t)) (calldata b) := by
  obtain ⟨v,hb⟩ := Decider.built h
  obtain ⟨ms,_,hd,_⟩ := decode_of_encoding (job.render (model t)) hb.engine.wire
    Backend.codec.toG1CodecLaws (TwoLeaf.arity b t) (TwoLeaf.encoded h b)
  have he : ((instances b).toList.map frWord).toArray = (instances b).map frWord := by
    apply Array.toList_inj.mp
    simp
  rw [he] at hd
  refine ⟨ms,_,TwoLeaf.enc,TwoLeaf.carried b,hd,rfl,TwoLeaf.decoded b,?_⟩
  rw [accBases]
  rw (config := {transparency := .default}) [TwoLeaf.collapsed b]
  exact ⟨(TwoLeaf.nonidentity b).1,(TwoLeaf.nonidentity b).2.1⟩

def Two (t : Target) : Prop :=
  ∃ job receipt Q, Delivered (deliveryBudget input t) input t (model t) job receipt ∧
    Joint (deliveryBudget input t) (model t) t job (sample true) (sample false) Q ∧
    ∀ b : Bool, AccNontrivial (job.render (model t)) (calldata b)

theorem two (h : TwoLeaf.Wide t) : Two t := by
  obtain ⟨job,r,hd,hr⟩ := h
  obtain ⟨Q,hq⟩ := joint hr (twoRegular t)
  exact ⟨job,r,Q,hd,hq,nontrivial hd.generated⟩

theorem twoClosed : Two .qvm ∧ Two WidenedWitness.pinned ∧ Two .direct ∧ Two (.optimized {}) :=
  let ⟨h₁,h₂,h₃,h₄⟩ := TwoLeaf.wideClosed
  ⟨two h₁,two h₂,two h₃,two h₄⟩

theorem twoOptimized {opts : Optimized.Options} (ho : options opts) : Two (.optimized opts) :=
  two (TwoLeaf.wideOptimized ho)

theorem twoPinned : ∃ job receipt src Q, TwoLeaf.PinnedRun job receipt src ∧
    Joint (deliveryBudget input WidenedWitness.pinned) (model WidenedWitness.pinned)
      WidenedWitness.pinned job (sample true) (sample false) Q ∧
    ∀ b : Bool, AccNontrivial (job.render (model WidenedWitness.pinned)) (calldata b) := by
  obtain ⟨job,r,src,hp⟩ := TwoLeaf.pinnedClosed
  obtain ⟨Q,hq⟩ := joint hp.replay (twoRegular _)
  exact ⟨job,r,src,Q,hp,hq,nontrivial hp.replay.generated⟩

#assert_axioms nontrivial [propext, Classical.choice, Quot.sound] native []
#assert_axioms two [propext, Classical.choice, Quot.sound] native []
#assert_axioms twoClosed [propext, Classical.choice, Quot.sound] native []
#assert_axioms twoOptimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms twoPinned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
