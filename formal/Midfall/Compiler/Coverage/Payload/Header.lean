import Midfall.Compiler.Coverage.Payload.Gtwo

/-! All point windows of the actual header agree with their EIP encodings, independently of the program suffix. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}

variable {key : Vk.Inputs} {pv : PlanView} {m : ConstraintSystemMeta}
  {gi : DeciderRequest.Model} {o : CertOut}


theorem header_word (h : Vk.Shape key pv.vk) (hi : i < 31) :
    LoweringV3.payloadWord pv i = ((Vk.header key).getD i ("",0)).2 := by
  rw [LoweringV3.payloadWord,← h.headerEq]
  simp only [List.getD,List.getElem?_take_of_lt hi]

theorem get_length (h : Vk.Shape key pv.vk) : 31 ≤ pv.vk.constants.length := by
  have hh := congrArg List.length h.headerEq
  rw [List.length_take,header_length] at hh
  exact hh ▸ min_le_right _ _

theorem header_read (h : Vk.Shape key pv.vk) (hi : i + n ≤ 31) :
    vkHeaderBytes pv i n =
      dump ((((Vk.header key).map Prod.snd).drop i).take n) := by
  have ht : pv.vk.constants.take (i + n) = (Vk.header key).take (i + n) := by
    rw [← h.headerEq,List.take_take,min_eq_left hi]
  rw [vkHeaderBytes,List.take_drop,ht,dump,List.take_drop,← List.map_take,← List.map_drop,
    List.foldl_map]
  rfl

theorem leading (key : Vk.Inputs) :
    ((Vk.header key).map Prod.snd).drop 11 =
      words (encodeG1 g1zGen) ++ encodeG2 key.params.g2 ++ encodeG2 key.params.sG2⁻¹ := by
  have h (labels : List String) (hs : labels.length = 8) (x : G2fold) :
      (labels.zip (encodeG2 x)).map Prod.snd = encodeG2 x :=
    List.map_snd_zip (by rw [size_g2,hs])
  simp only [Vk.header,constants,List.map_append]
  rw [h _ rfl,h _ rfl]
  generalize encodeG1 g1zGen = a
  rfl

theorem g1_header (h : Vk.Shape key pv.vk) :
    vkG1Words pv vkG1BaseSlot = g1CodecC.toEip g1zGen := by
  change vkHeaderBytes pv 11 4 = _
  rw [header_read h (by decide),leading,List.append_assoc,List.take_append_of_le_length (by rfl),
    List.take_of_length_le (by rfl),dump_words,point]

theorem g2s (h : Vk.Shape key pv.vk) :
    vkG2Words pv vkG2BaseSlot = g2foldToEip key.params.g2 ∧
    vkG2Words pv vkNegSG2BaseSlot = g2foldToEip key.params.sG2⁻¹ := by
  have he : ((Vk.header key).map Prod.snd).drop 15 =
      encodeG2 key.params.g2 ++ encodeG2 key.params.sG2⁻¹ := by
    rw [show 15 = 11 + 4 from rfl,← List.drop_drop,leading,List.append_assoc]
    rfl
  constructor
  · change vkHeaderBytes pv 15 8 = _
    rw [header_read h (by decide),he,List.take_append_of_le_length (size_g2 _).ge,
      List.take_of_length_le (size_g2 _).le,two]
  · change vkHeaderBytes pv 23 8 = _
    rw [header_read h (by decide),show 23 = 15 + 8 from rfl,← List.drop_drop,he,
      List.drop_append_of_le_length (size_g2 _).ge,List.drop_eq_nil_of_le (size_g2 _).le,
      List.nil_append,List.take_of_length_le (size_g2 _).le,two]

end Payload


#assert_axioms Payload.header_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.get_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.header_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.leading [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.g1_header [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.g2s [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
