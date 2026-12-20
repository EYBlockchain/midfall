import Midfall.Compiler.Coverage.VkAdvertised
import Midfall.Compiler.Coverage.VkClasses
import Midfall.Compiler.Coverage.VkBounds

/-! Interface from the actual padded QVM key to plan construction. Selection, lengths, packed data and guards are shared with the standard planner. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkQvmG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkQvmG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk

variable {i : Inputs} {gi : DeciderRequest.Model} {m : ConstraintSystemMeta}
  {x : Release.Pinned.Request} {q : DeciderRequest.Input}
  {t : Decider.Target} {c : Codegen.Target}

open Midfall.Generator.PlanNew
open Midfall.Generator.QuotientEvaluator
open Midfall.Generator.QuotientValidator

def fromBuild (q : QuotientProgramBuild) : VkQuotientBuild := ⟨q.bytes,q.consts⟩

variable {n : Counts} {a : QuotientProgramBuild}

private theorem pad_eq (tag : String) (j : Nat) (xs : List Word256) :
    (padded tag j xs).map Prod.snd = xs ++ List.replicate (j - xs.length) 0 := by
  simp [padded,Function.comp_def]

theorem carries (i : Inputs) (h : needed (fromBuild a) ≤ n) :
    vkCarriesBuild (qvm i n (fromBuild a)) a = true := by
  let cs := padded "quotient_const" n.1 a.consts
  let ps := padded "quotient_program" n.2 (PackedProgramCodec.encodeWords a.bytes)
  have hl : cs.length = n.1 := padded_length _ h.1
  have hp : ps.length = n.2 := padded_length _ (fits_packed h)
  have he : ((qvm i n (fromBuild a)).constants.map Prod.snd).drop 31 =
      cs.map Prod.snd ++ ps.map Prod.snd := by
    simp only [qvm,written,fromBuild,List.map_append,List.append_assoc]
    rw [List.drop_left' (show ((header i).map Prod.snd).length = 31 from
      (List.length_map ..).trans (header_length i))]
  have hd : ((qvm i n (fromBuild a)).constants.map Prod.snd).drop (31+n.1) =
      ps.map Prod.snd := by
    rw [← List.drop_drop,he,List.drop_left' ((List.length_map ..).trans hl)]
  unfold vkCarriesBuild
  simp only [show (qvm i n (fromBuild a)).quotientConstOffsetWords = some 31 from rfl,
    show (qvm i n (fromBuild a)).quotientProgramOffsetWords = some (31+n.1) from rfl,he,hd]
  change (_ == _ && _ == _) = true
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨(List.take_left' ((List.length_map ..).trans hl)).trans (pad_eq ..),
    (List.take_of_length_le ((List.length_map ..).trans hp).le).trans (pad_eq ..)⟩

theorem template (i : Inputs) (h : needed (fromBuild a) ≤ n) (p : Ptr)
    (mem : VerifierMemoryLayout) (sel : SelectorFoldPlan) (op : QuotientOperandModel)
    (hs : mem.quotientStackHi - mem.quotientStackMptr = op.stackWords * 32) :
    ∃ prog, quotientTemplateProgram a (qvm i n (fromBuild a)) p mem sel op =
        .ok (prog,mem.quotientStackMptr,QuotientFold.QuotientStateSlots.new mem.quotientTmpMptr) ∧
      prog.len = a.bytes.size ∧ prog.constMptr = pn (p.add 31) ∧
      prog.programMptr = pn (p.add (31+n.1)) := by
  have hc : a.consts.length ≤ n.1 := h.1
  have hp : (PackedProgramCodec.encodeWords a.bytes).length ≤ n.2 := fits_packed h
  simp only [quotientTemplateProgram,quotientVmGuards,qvm,
    show Generator.wordBytes = 32 from rfl,hs,bne_self_eq_false,Bool.false_eq_true,ite_false,
    hc,hp,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

abbrev planner (gi : DeciderRequest.Model) := vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs

theorem attempt_iff {f : FieldCtx (Fr r)} {cs : ConstraintSystem (Fr r)}
    {b : VkQuotientBuild} :
    attempt (vkBuildEnvOf f cs) i n = .ok b ↔
    ∃ p m d l plan build,
      metaDataForStableStaticLayoutInputs Features.solidity (vkBuildEnvOf f cs) i (zeroed i n) =
        .ok (p,m,d,l) ∧ quotientProgramPlan f cs m d = .ok plan ∧
      buildQuotientProgramItems plan.items plan.selectorFold = .ok build ∧ fromBuild build = b := by
  constructor
  · intro h
    obtain ⟨p,m,d,l,pl,hm,hp,hb⟩ := replay (standard f cs) h
    obtain ⟨build,hbu,he⟩ := Certified.cert_except_bind_ok hb
    exact ⟨p,m,d,l,pl,build,hm,hp,hbu,Except.ok.inj he⟩
  · rintro ⟨p,m,d,l,pl,build,hm,hp,hbu,rfl⟩
    rw [attempt,hm]
    change (quotientProgramPlan f cs m d >>= fun z =>
      buildQuotientProgramItems z.items z.selectorFold >>= fun a => .ok (fromBuild a)) = _
    rw [hp]
    simp only [bind,Except.bind,hbu]


end Vk

variable {gi : DeciderRequest.Model} {m : ConstraintSystemMeta}
  {x : Release.Pinned.Request} {q : DeciderRequest.Input}
  {t : Decider.Target} {c : Codegen.Target}
  {good : Vk.Counts → Prop} {rank : Vk.Counts → Nat}

theorem Advertised.vkQvm (h : Advertised t q) (hd : q.Denotes t gi) (m : ConstraintSystemMeta)
    (hr : Vk.Ranked (Vk.planner gi) (buildInputsOf gi m) good rank) :
    ∃ n b, good n ∧ Vk.attempt (Vk.planner gi) (buildInputsOf gi m) n = .ok b ∧
      Vk.needed b ≤ n ∧
      generateVk (P := pairingC) Features.solidity (Vk.planner gi) gi.codecs (buildInputsOf gi m) =
        .ok (Vk.qvm (buildInputsOf gi m) n b) := by
  rw [Vk.codecs hd]
  exact hr.generated (Vk.standard ..) (h.vkValid hd m)

theorem BaseAdvertised.vkQvm (h : BaseAdvertised c x) (m : ConstraintSystemMeta)
    (hr : Vk.Ranked (Vk.planner x.input) (buildInputsOf x.input m) good rank) :
    ∃ n b, good n ∧ Vk.attempt (Vk.planner x.input) (buildInputsOf x.input m) n = .ok b ∧
      Vk.needed b ≤ n ∧
      generateVk (P := pairingC) Features.solidity (Vk.planner x.input) x.input.codecs
        (buildInputsOf x.input m) = .ok (Vk.qvm (buildInputsOf x.input m) n b) :=
  hr.generated (Vk.standard ..) (h.vkValid m)

#assert_axioms Advertised.vkQvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.vkQvm [propext, Classical.choice, Quot.sound] native []

#assert_axioms Vk.carries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.attempt_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

