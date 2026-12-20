import Midfall.Compiler.Coverage.Vm.StorageAssembly
import Midfall.Compiler.Coverage.Vm.LiteralVerified
import Midfall.Compiler.Coverage.Vm.OptVerify
import Midfall.Compiler.Coverage.Vm.Sizes

/-! A typed Direct fold supplies the expression, address and local-size bounds of both optimizer branches. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Release Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Solidity.Bundle}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Direct (Write Build)
open Direct.Structured (Bindings Output bindings)
open Syntax.Access (OptimizerInput)
open Source (Body)
open Optimized.Emit (Generated)
open Midfall.Generator.QuotientFold (sortedNats)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {o : Direct.Product} {db : Build} {fs : Body} {v : Key} {n fuel : Nat}
  {l : Vm.Plan} {D : Bindings} {O : Output} {δ : FrR} {f : Vm.Frame}
  {opts : Optimized.Options} {g : Generated}

theorem Writes.Image.optimizer (h : Writes.Image l D db)
    (hi : Initial v n b cs) (hb : bindings v δ l = some D)
    (ht : Qvm.Stream v f db.gs) (hc : l.sortedSimple = Qvm.columns v)
    (hs : Writes.Suitable l D O)
    (hn : db.layout.count = db.gs.length + O.terms.size)
    (hh : db.layout.count ≤ 32768)
    (he : fs = (Callback.weighted db.layout O.terms.toList).map Write.emit) :
    OptimizerInput db fs := by
  have hp := h.printed hb ht hc (by omega)
  refine ⟨hp,h.challenge.symm ▸ h.mem.batch.1,h.result.symm ▸ h.mem.dest.1,
    ?_,?_,hh,ht.count,_,he,hp.middle h.mem.inputs ?_ hs.terms⟩
  · rw [h.temp]
    exact (h.mem.stack.trans_lt h.mem.bound).trans (by decide)
  · rw [h.simple,hc]; exact Qvm.column_bound hi
  · rw [Array.length_toList]; omega

theorem Assembly.direct_columns (h : Assembly q t gi b cs cfg B) :
    B.base.output.out.plan.sortedSimple = Qvm.columns gi.vk := by
  have ho : (schedule gi.vk b cs).selectors.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  rw [h.frame.sorted,sortedNats,List.mergeSort_eq_self (· ≤ ·) (ho.imp (fun e => le_of_lt e))]
  rfl

theorem Assembly.direct_count (h : Assembly q t gi b cs cfg B) :
    B.base.output.out.plan.meta_.protocol.quotient.total ≤ 833 := by
  rw [h.frame.origin.metadata]
  exact (Qvm.Trace.bounded h.frame.initial _).count

theorem Assembly.direct_lowered (h : Assembly q t gi b cs cfg B)
    (ho : B.base = .direct o fs) :
    Direct.Generated gi o ∧ Direct.parse o.build = some fs ∧ Direct.Specific o := by
  have hl := h.plan.lowered
  rw [ho] at hl
  cases hl with
  | direct hg hp hs => exact ⟨hg,hp,hs⟩

#assert_axioms Writes.Image.optimizer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_lowered [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
