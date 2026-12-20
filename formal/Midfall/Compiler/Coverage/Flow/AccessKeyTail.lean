import Midfall.Compiler.Coverage.SyntaxKey
import Midfall.Compiler.Coverage.Assembly

/-! Only constants appended after the common key header can introduce additional comment text. -/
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

/-- The first 31 entries are already fixed by the header theorem. -/
def NamedTail (xs : Vk.Constants) := Named (xs.drop 31)

structure Extra (v : Halo2VerifyingKey) : Prop where
  words : NamedTail v.constants
  labels : ∀ l ∈ v.quotientConstLabels, Comment l.toList
  headers : ∀ p ∈ v.quotientConstHeaders, ∀ l ∈ p.2, Comment l.toList

theorem comments (h : Extra v) (hv : Vk.Shape i v) : Comments v := by
  apply Syntax.Key.of_named _ h.labels h.headers
  rw [←List.take_append_drop 31 v.constants]
  apply named_append _ h.words
  rw [hv.headerEq]
  exact Syntax.Key.header i

theorem NamedTail.take (h : NamedTail xs) (i : Nat) : NamedTail (xs.take i) := by
  rw [NamedTail,List.drop_take]
  exact fun _ hp => h _ (List.mem_of_mem_take hp)

theorem NamedTail.append (h : NamedTail xs) (hy : Named ys) : NamedTail (xs ++ ys) := by
  rw [NamedTail,List.drop_append]
  exact named_append h (fun _ hp => hy _ (List.mem_of_mem_drop hp))

theorem NamedTail.update {value : Word256} {site : String}
    (h : NamedTail xs) (hc : Comment s.toList)
    (hu : listSetMut xs n (s,value) site = .ok ys) : NamedTail ys := by
  have he : ys = xs.set n (s,value) := by
    unfold listSetMut at hu
    rw [List.set_eq_take_append_cons_drop]
    split at hu
    · rename_i hn
      cases hu
      simp only [hn,ite_true,List.append_assoc,List.singleton_append]
    · cases hu
  rw [he,NamedTail,List.drop_set]
  split
  · exact h
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_set]
    split
    · exact hc
    · exact h _ (List.getElem_mem _)

theorem repeatWord (hc : Comment s.toList) (n : Nat) :
    Named (List.replicate n (s,0)) := by
  intro p hp
  rw [(List.mem_replicate.mp hp).2]
  exact hc

theorem mappedWord (hc : Comment s.toList) (xs : List Word256) :
    Named (xs.map (Prod.mk s)) := by
  intro p hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  exact hc

theorem base (hg : generateBaseVk (P := pairingC) codecs i = .ok v) : Extra v := by
  unfold generateBaseVk at hg
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok hg
  unfold generateBaseVkBody at ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨cs,hc,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
  cases ok
  refine ⟨?_,(fun _ h => by cases h),(fun _ h => by cases h)⟩
  change Named (cs.drop 31)
  rw [List.drop_eq_nil_of_le (generateBaseVkHeader_length hc).le]
  exact fun _ h => by cases h

#assert_axioms comments [propext, Classical.choice, Quot.sound] native []
#assert_axioms NamedTail.take [propext, Classical.choice, Quot.sound] native []
#assert_axioms NamedTail.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms NamedTail.update [propext, Classical.choice, Quot.sound] native []
#assert_axioms repeatWord [propext, Classical.choice, Quot.sound] native []
#assert_axioms mappedWord [propext, Classical.choice, Quot.sound] native []
#assert_axioms base [propext, Classical.choice, Quot.sound] native []
end Flow.KeyEmission
end

end Midfall.CheckedGenerator.Coverage
