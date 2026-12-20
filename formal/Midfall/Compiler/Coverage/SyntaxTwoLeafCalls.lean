import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodWire
import Midfall.Compiler.Coverage.SyntaxTwoLeafBadWire
import Midfall.Compiler.Coverage.SyntaxTwoLeafNative
import Midfall.Compiler.Coverage.SyntaxTwoLeafIssued

/-! Both independent calls are encoded by each F2 compiler output on one shared build. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open WidenedWitness (Sample Wire)
open Midfall.LoweringV3

def sample (b : Bool) : Sample := ⟨proof b,instances b,calldata b⟩

def messages (b : Bool) := if b then Good.messages else Bad.messages

theorem packet (b : Bool) :
    Wire (proof b) (instances b) (calldata b) (messages b) 32 102 5 := by
  cases b
  · exact Bad.packet
  · exact Good.packet

theorem distinct :
    proof true ≠ proof false ∧ instances true ≠ instances false ∧ calldata true ≠ calldata false := by
  have p : (proof true).data.toList[0]? ≠ (proof false).data.toList[0]? := by decide +kernel
  have i : (instances true)[4]? ≠ (instances false)[4]? := by decide +kernel
  have c : (calldata true).data.toList[116]? ≠ (calldata false).data.toList[116]? := by decide +kernel
  exact ⟨fun h => p (congrArg (fun x : Bytes => x.data.toList[0]?) h),
     fun h => i (congrArg (fun x : Array (Fr r) => x[4]?) h),
     fun h => c (congrArg (fun x : Bytes => x.data.toList[116]?) h)⟩

theorem arity (b : Bool) (t : Decider.Target) : (instances b).size = (model t).cfg.numInstances := by
  cases b <;> rfl

theorem encoded {t : Decider.Target} {fuel : Nat} {a : Decider.Build}
    (h : Decider.generate fuel (model t) t = some a) (b : Bool) :
    Decider.Enc (model t) a.out (proof b) (instances b) = .ok (calldata b) := by
  obtain ⟨v,hb⟩ := Decider.built h
  exact (packet b).encoded rfl (arity b t) (counts t) hb.engine.schedule

def DeliveredCalls (t : Decider.Target) : Prop :=
  ∃ a r, Delivered (deliveryBudget input t) input t (model t) a r ∧
    ∀ b : Bool, Decider.Enc (model t) a.out (proof b) (instances b) = .ok (calldata b)

theorem calls {t : Decider.Target} (hl : Legal t) : DeliveredCalls t := by
  obtain ⟨a,r,h⟩ := issued hl
  exact ⟨a,r,h,encoded h.generated⟩

theorem fourCalls :
    DeliveredCalls .qvm ∧ DeliveredCalls WidenedWitness.pinned ∧
    DeliveredCalls .direct ∧ DeliveredCalls (.optimized {}) :=
  ⟨calls trivial,calls pinnedLegal,calls trivial,calls (by decide)⟩

#assert_axioms packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms arity [propext, Classical.choice, Quot.sound] native []
#assert_axioms encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms fourCalls [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
