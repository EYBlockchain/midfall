import Midfall.Compiler.Coverage.Flow.AccessKeyReserve

/-! Both QVM implementations leave valid text in the key’s constant table and program suffix. -/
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

theorem finish {lc : VkLayoutChecked} (hs : Extra st.vk)
    (ok : generateVkFillAndFinal f env i st lc = .ok v) : Extra v := by
  simp only [generateVkFillAndFinal] at ok
  obtain ⟨_,hc,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,hp,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  have ha := through hc hs (fun _ _ _ h hu => constant h hu)
  have hb := through hp ha (fun _ _ _ h hu => program h hu)
  split at ok
  · split at ok
    · obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      cases ok
      exact ⟨hb.words,hb.labels,hb.headers⟩
    · cases ok
  · cases ok

theorem original (hg : generateVk (P := pairingC) f env codecs i = .ok v) : Extra v := by
  unfold generateVk at hg
  obtain ⟨_,hb,hg⟩ := Certified.cert_except_bind_ok hg
  obtain ⟨st,hr,hg⟩ := Certified.cert_except_bind_ok hg
  have hs : Extra st.vk := through (P := fun s : VkReservationState => Extra s.vk)
    hr (base hb) (fun _ _ _ h he => reserve h he)
  unfold generateVkFinalize at hg
  obtain ⟨_,_,hg⟩ := Certified.cert_except_bind_ok hg
  exact finish hs hg

theorem payload (h : Extra v) (a : QuotientProgramBuild) :
    Extra (Arithmetic.payload v a) := by
  refine ⟨(h.words.append (mappedWord (s := "quotient_const") (by decide +kernel) _)).append ?_,
    h.labels,h.headers⟩
  apply named_append (mappedWord (s := "quotient_program") (by decide +kernel) _)
  exact repeatWord (s := "quotient_program") (by decide +kernel) 1

theorem relative {rel : Arithmetic.Candidate} {δ : Fr r} {c : ConstraintSystem (Fr r)}
    (h : Extra v) (hg : Arithmetic.candidate (frFieldCtx δ) c m v = .ok rel) :
    Extra rel.key := by
  unfold Arithmetic.candidate at hg
  obtain ⟨_,_,hg⟩ := Certified.cert_except_bind_ok hg
  obtain ⟨⟨_,a⟩,_,hg⟩ := Certified.cert_except_bind_ok hg
  dsimp only at hg
  split at hg
  · cases hg
    exact payload h a
  · cases hg

#assert_axioms finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms original [propext, Classical.choice, Quot.sound] native []
#assert_axioms payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms relative [propext, Classical.choice, Quot.sound] native []
end Flow.KeyEmission
end

end Midfall.CheckedGenerator.Coverage
