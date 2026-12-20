import Midfall.Compiler.Coverage.Flow.AccessKeyTail

/-! Direct keys add decimal coefficient labels and table section headings from the gate list. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}


namespace Flow.KeyEmission

open Syntax (Comment)
open Syntax.Key (Named Comments named_append)
open Generator.QuotientFold Generator.QuotientBlocks Generator.PlanNew
variable {i : Vk.Inputs} {v u : Halo2VerifyingKey}
    {env : VkBuildEnv QuotientProgramPlan} {codecs : VkPointCodecs G₁z G2fold}
    {n k : Nat} {s : String} {xs ys : Vk.Constants} {xs' : List Word256}
    {f : Features} {st st' : VkReservationState} {gs : Direct.Gates}
    {m : ConstraintSystemMeta} {l : Vm.Plan} {gc : GeneratorConfig}
    {o : CertOut} {typed : Bool} {db : Direct.Build}

theorem labels (gs : Direct.Gates) :
    ∀ p ∈ Direct.table gs, Comment p.label.toList ∧ ∀ s ∈ p.headers, Comment s.toList := by
  intro p hp
  obtain ⟨⟨x,j⟩,_,rfl⟩ := List.mem_map.mp hp
  constructor
  · change Comment ("QC_" ++ toString j ++ " = " ++ toString x.val).toList
    simp only [String.toList_append]
    exact ((Comment.append (by decide +kernel) (.decimal j)).append
      (by decide +kernel)).append (.decimal _)
  · simp only [Direct.entry]
    split
    · decide +kernel
    · simp

theorem direct (hg : generateVkDirect (P := pairingC) codecs i (Direct.table gs) = .ok v) :
    Extra v := by
  simp only [generateVkDirect] at hg
  obtain ⟨vk,hb,ok⟩ := Certified.cert_except_bind_ok hg
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
    cases ok
    refine ⟨(base hb).words.append ?_,?_,?_⟩
    · intro p hp
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      exact (by decide +kernel : Comment "quotient_const".toList)
    · intro l hl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      exact (labels _ p hp).1
    · intro p hp
      obtain ⟨⟨w,j⟩,hw,e⟩ := List.mem_filterMap.mp hp
      dsimp only at e
      split at e
      · cases e
      · cases e
        exact (labels _ w (List.fst_mem_of_mem_zipIdx hw)).2
  · cases ok

#assert_axioms labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct [propext, Classical.choice, Quot.sound] native []
end Flow.KeyEmission
end

end Midfall.CheckedGenerator.Coverage
