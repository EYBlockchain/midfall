import Midfall.Compiler.Coverage.Flow.AccessKeyTail

/-! Reservation, literal and bytecode writes preserve all comment boundaries in the original QVM key. -/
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

theorem through {α β : Type} {P : α → Prop} {a b : α} {xs : List β}
    {g : α → β → Except Fault α}
    (ho : xs.foldlM g a = .ok b) (hi : P a)
    (hs : ∀ a x b, P a → g a x = .ok b → P b) : P b := by
  induction xs generalizing a with
  | nil => cases ho; exact hi
  | cons x xs ih =>
    rw [List.foldlM_cons] at ho
    obtain ⟨a',ha',ho⟩ := Certified.cert_except_bind_ok ho
    exact ih ho (hs a x a' hi ha')

theorem reserve (h : Extra st.vk) (hr : reserveStep f env i n st k = .ok st') : Extra st'.vk := by
  unfold reserveStep at hr
  split at hr
  · cases hr; exact h
  · obtain ⟨_,_,hr⟩ := Certified.cert_except_bind_ok hr
    obtain ⟨_,_,hr⟩ := Certified.cert_except_bind_ok hr
    have hc := (h.words.take n).append
      (repeatWord (s := "quotient_const") (by decide +kernel) st.quotientConstWords)
    have hp := hc.append
      (repeatWord (s := "quotient_program") (by decide +kernel) st.quotientProgramWords)
    dsimp only at hr
    split at hr <;> cases hr <;> exact ⟨hp,h.labels,h.headers⟩

theorem constant {p : Word256 × Nat} (h : Extra v)
    (hc : fillConstStep n v p = .ok u) : Extra u := by
  obtain ⟨w,j⟩ := p
  unfold fillConstStep at hc
  obtain ⟨_,hw,hc⟩ := Certified.cert_except_bind_ok hc
  cases hc
  exact ⟨h.words.update (by decide +kernel) hw,h.labels,h.headers⟩

theorem program {p : Word256 × Nat} (h : Extra v)
    (hc : fillProgramStep n v p = .ok u) : Extra u := by
  obtain ⟨w,j⟩ := p
  unfold fillProgramStep at hc
  obtain ⟨_,hw,hc⟩ := Certified.cert_except_bind_ok hc
  cases hc
  exact ⟨h.words.update (by decide +kernel) hw,h.labels,h.headers⟩

#assert_axioms through [propext, Classical.choice, Quot.sound] native []
#assert_axioms reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms program [propext, Classical.choice, Quot.sound] native []
end Flow.KeyEmission
end

end Midfall.CheckedGenerator.Coverage
