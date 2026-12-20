import Midfall.Compiler.Coverage.Vm.DirectGeometry

/-! Recover the exact typed callback, constant address and scratch allocation from the executed Direct planner. -/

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

open Midfall.Generator.PlanNew (pn envOf)
open Vm.Execution (vkBase)
open Direct.Structured (inputsAt)

structure TypedDirect (cs : ConstraintSystem FrR) (δ : FrR) (l : Vm.Plan) (db : Build) :
    Prop where
  vk : l.vkMptr = l.memory.vkMptr
  instancePtr : db.layout.instancePtr = pn l.memory.instanceEvalMptr
  scratch : db.layout.stackWords = 0
  families : Callback.family cs δ {l with direct := none} db.layout = .ok db.families

theorem TypedDirect.planned {C : ConstraintSystem FrR} {a : GeneratorConfig}
    {raw : ConstraintSystemMeta} {vk : Halo2VerifyingKey} {gs : Direct.Gates}
    (h : Direct.plan δ C a raw vk gs true = .ok (l,db)) : TypedDirect C δ l db := by
  unfold Direct.plan at h
  obtain ⟨⟨vp,m,dat,pre⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨proof,_,h⟩ := Runs.bind.mp h
  obtain ⟨scratch,hx,h⟩ := Runs.bind.mp h
  have hz : (0 : Nat) = scratch := Except.ok.inj hx
  subst scratch
  obtain ⟨pcs,_,h⟩ := Runs.bind.mp h
  obtain ⟨acc,_,h⟩ := Runs.bind.mp h
  obtain ⟨mem,hm,h⟩ := Runs.bind.mp h
  obtain ⟨cfg₀,hm₀⟩ := memoryLayoutFor_new _ _ _ _ _ _ hm
  have hv : vp = mem.vkMptr := by rw [hm₀]; rfl
  cases ho : vk.quotientConstOffsetWords with
  | none => simp only [ho] at h; contradiction
  | some off =>
    simp only [ho] at h
    obtain ⟨entries,he,h⟩ := Runs.bind.mp h
    obtain ⟨parts,_,h⟩ := Runs.bind.mp h
    obtain ⟨recd,_,h⟩ := Runs.bind.mp h
    split at h
    · cases h
      exact ⟨hv,rfl,rfl,he⟩
    · contradiction
    · contradiction

theorem TypedDirect.generated (hg : Direct.generate gi true = .ok o) :
    TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build := by
  unfold Direct.generate at hg
  split at hg
  · contradiction
  · cases gs : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList with
    | none => simp only [gs] at hg; contradiction
    | some gates =>
      simp only [gs] at hg
      obtain ⟨raw,_,hg⟩ := Runs.bind.mp hg
      obtain ⟨vk,_,hg⟩ := Runs.bind.mp hg
      obtain ⟨fp,_,hg⟩ := Runs.bind.mp hg
      obtain ⟨⟨pl,d⟩,hplan,hg⟩ := Runs.bind.mp hg
      obtain ⟨model,_,hg⟩ := Runs.bind.mp hg
      split at hg
      · cases hg
        exact planned hplan
      · cases hg

#assert_axioms TypedDirect.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms TypedDirect.generated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
