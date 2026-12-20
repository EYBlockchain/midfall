import Midfall.Compiler.Coverage.Vm.DirectTyped

/-! Memory separation and exact callback texts for every typed Direct result, with no supplied shape or parser witnesses. -/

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

open Vm.Execution (vkBase mainSlot)
open Direct.Structured (inputsAt)

theorem Writes.Storage.allocate (h : Writes.Storage l D n)
    (hx : mainSlot l + 32*b ≤ l.memory.quotientStackMptr) :
    Writes.Storage l D b := { h with state := hx }

theorem TypedDirect.image (ht : TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build)
    (hg : Direct.Generated gi o) (hs : Direct.Specific o)
    (hw : Writes.Storage o.result.out.plan D n) :
    Writes.Image o.result.out.plan D o.build := by
  let l := o.result.out.plan
  let off := l.vk.quotientConstOffsetWords.getD 0
  have p := hg.plan
  have hl := hs.1.2.2.1
  rw [Direct.Layout.power,p.state,p.stack] at hl
  have hx : mainSlot l + 32*(2 + o.build.layout.count) ≤ l.memory.quotientStackMptr := by
    change l.memory.quotientTmpMptr + _ ≤ _
    change l.memory.quotientTmpMptr + _ + _ ≤ l.memory.quotientStackMptr at hl
    omega
  refine ⟨hw.allocate hx,p.metaData,ht.instancePtr,p.selector,p.state,p.stack,ht.scratch,
    p.challenge,p.result,p.columns,off,?_,?_⟩
  · have hb := hs.2.2.2.2.2.2.2.2.2.2.1
    rw [ht.vk] at hb
    exact hb
  · obtain ⟨_,_,_,_,_,_,_,_,_,hc,_,hb,_⟩ := hs
    rw [Direct.table_length] at hc
    rw [Midfall.LoweringV2.Halo2VerifyingKey.runtimeBytes_size,hc] at hb
    change 1 + 32*(off + (Direct.pool o.build.gs).length) ≤ l.vk.len + 1 at hb
    exact Nat.le_of_add_le_add_right (by rw [Nat.add_comm _ 1]; exact hb)

theorem TypedDirect.text (ht : TypedDirect v.cs δ l db)
    (hd : v.cs.degree = .ok v.csDegree)
    (hr : bindings v δ l = some D)
    (hc : Direct.Structured.compile v D.input = .ok O) :
    db.families.lines = (Callback.weighted db.layout O.terms.toList).map Write.text := by
  obtain ⟨I,hi,hu⟩ := Option.bind_eq_some_iff.mp (Direct.Structured.bindings_ok hr).1
  obtain ⟨ps,_,hu⟩ := Option.bind_eq_some_iff.mp hu
  cases hu
  have hf := Callback.family_ok (l := {l with direct := none}) db.layout hd hi hc
  exact congrArg Direct.Families.lines (Except.ok.inj (ht.families.symm.trans hf))

#assert_axioms Writes.Storage.allocate [propext, Classical.choice, Quot.sound] native []
#assert_axioms TypedDirect.image [propext, Classical.choice, Quot.sound] native []
#assert_axioms TypedDirect.text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
