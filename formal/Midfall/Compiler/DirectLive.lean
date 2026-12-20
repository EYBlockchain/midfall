import Midfall.Compiler.GuardedSource
import Midfall.Compiler.VmExecution.Certificate

/-! Both evaluators read the same kind of input state. Recover the
Direct constant table from the actual byte window. No extra assumption
about any emitted literal, memory value, or table entry is needed. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)
open Direct.Structured (Bindings Output guardBody guardText guardValid bindings)
open Vm.Execution (Live vkBase ySlot window_loaded window_runtime resultSlot selectorSlot)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3.VkClean (wordFrom_append_head wordFrom_drop wordFrom_wordToBytesBE)
open Midfall.LoweringV3.VkWindow (runtimeBytes_length)
open Direct.Structured (Setup Constants)
open Direct (Build Product)


theorem slice_read {bs : Bytes} {i : Nat} {w : Word256}
    (h : Vm.slice bs i 32 = bytesToNats (wordToBytesBE w)) :
    wordFrom bs.data.toList i = w := by
  have he : (bs.data.toList.drop i).take 32 = (wordToBytesBE w).data.toList := by
    simp only [Vm.slice, bytesToNats, ← List.map_drop, ← List.map_take] at h
    exact (List.map_injective_iff.mpr (fun _ _ => UInt8.toNat_inj.mp)) h
  rw [wordFrom_drop]
  conv_lhs =>
    arg 1
    rw [← List.take_append_drop 32 (bs.data.toList.drop i), he]
  have hlen : (wordToBytesBE w).data.toList.length = 32 := Midfall.LoweringV2.wordToBytesBE_size w
  exact (wordFrom_append_head _ _ hlen).trans
    (wordFrom_wordToBytesBE _)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {o : Product} {fs : Body} {B : Bindings} {M : Vm.Memory}

theorem table_constants (h : Direct.Specific o)
    (hp : ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr)
    (hl : Live o.result.out.plan B M s) : Constants o.build s := by
  let l := o.result.out.plan
  let off := l.vk.quotientConstOffsetWords.getD 0
  obtain ⟨_, _, _, _, _, _, _, _, _, hw, base, bound, carried⟩ := h
  have hb : 1 + 32 * (off + (Direct.table o.build.gs).length) ≤ l.vk.len + 1 := by
    rw [← hw, ← runtimeBytes_length]
    exact bound
  have hp' : pn l.vkMptr = vkBase l := hp
  intro i w hi
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
  have fit : 32*(off+i) + 32 ≤ l.vk.len := by omega
  have he : o.build.layout.constPtr i = vkBase l + 32 * (off+i) := by
    rw [Direct.Layout.constPtr, base, Nat.add_assoc, ← Nat.mul_add]
    exact congrArg (· + 32 * (off+i)) hp'
  have hk := Direct.carried_word carried hi
  rw [heap, he, window_loaded hl.key _ fit, window_runtime]
  exact slice_read hk

theorem direct_constants (h : Direct.Certificate gi o)
    (hp : ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr)
    (hl : Live o.result.out.plan B M s) : Constants o.build s :=
  table_constants s h.mode hp hl

theorem direct_setup (h : Direct.Certificate gi o)
    (hp : ptrAddr o.result.out.plan.vkMptr = ptrAddr o.result.out.plan.memory.vkMptr)
    (hl : Live o.result.out.plan B M s) :
    Setup o.build B M (M 0 (ySlot o.result.out.plan)) s := by
  exact ⟨hl.reads, by rw [h.generated.plan.challenge]; exact hl.y, direct_constants s h hp hl⟩

#assert_axioms slice_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms table_constants [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_constants [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_setup [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
