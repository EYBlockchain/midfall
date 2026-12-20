import Midfall.Compiler.Coverage.VkPack
import Midfall.Compiler.Coverage.VkDirect

/-! The exact payload checks of Vm.pinned and Direct.carried hold of the constructed keys. Program and constant words are bound to the returned byte image following INVALID. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkImageG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkImageG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


theorem image (v : Halo2VerifyingKey) :
    bytesToNats v.runtimeBytes = 254 :: Vm.tableBytes (Source.Key.words v) := by
  rw [bytesToNats,Source.Key.image,Source.Key.bytes,List.map_cons,List.map_flatMap]
  rfl

theorem table_length (xs : List Word256) :
    (Vm.tableBytes xs).length = 32*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : (bytesToNats (wordToBytesBE x)).length = 32 := by
      simp [bytesToNats,Midfall.LoweringV2.wordToBytesBE_size]
    change (bytesToNats (wordToBytesBE x) ++ Vm.tableBytes xs).length = _
    rw [List.length_append,h,ih,List.length_cons]
    omega

theorem drop_table {v : Halo2VerifyingKey} {a b : List Word256} {off : Nat}
    (h : v.constants.map Prod.snd = a ++ b) (ho : a.length = off) :
    ∃ tail, (bytesToNats v.runtimeBytes).drop (1+32*off) = Vm.tableBytes b ++ tail := by
  rw [image,Nat.add_comm 1,List.drop_succ_cons]
  have hl : (Vm.tableBytes a).length = 32*off := by rw [table_length,ho]
  simp only [Source.Key.words,h,Vm.tableBytes,List.flatMap_append,List.append_assoc] at hl ⊢
  rw [List.drop_left' hl]
  exact ⟨_,rfl⟩

theorem slice_words {v : Halo2VerifyingKey} {a b rest : List Word256} {off : Nat}
    (h : v.constants.map Prod.snd = a ++ b ++ rest) (ho : a.length = off) :
    Vm.slice v.runtimeBytes (1+32*off) (32*b.length) = Vm.tableBytes b := by
  rw [List.append_assoc] at h
  obtain ⟨ys,he⟩ := drop_table h ho
  rw [Vm.slice,he]
  have hb : Vm.tableBytes (b ++ rest) = Vm.tableBytes b ++ Vm.tableBytes rest := by
    simp [Vm.tableBytes]
  rw [hb,List.append_assoc,List.take_left' (table_length b)]

theorem direct_carried (i : Inputs) (ts : List VkTableWord) :
    Direct.carried (direct i ts) ts = true := by
  rw [Direct.carried,List.all_eq_true]
  rintro ⟨w,j⟩ hm
  have hjw : ts[j]? = some w := List.mem_zipIdx_iff_getElem?.mp hm
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hjw
  let a := (header i).map Prod.snd ++ (ts.take j).map (·.value)
  let rest := (ts.drop (j+1)).map (·.value)
  have ha : a.length = 31+j := by
    simp [a,header_length,Nat.min_eq_left hj.le]
  have he : (direct i ts).constants.map Prod.snd = a ++ [ts[j].value] ++ rest := by
    have ht : ts = ts.take j ++ [ts[j]] ++ ts.drop (j+1) := by
      rw [List.take_append_getElem hj,List.take_append_drop]
    simp only [direct,List.map_append,List.map_map,Function.comp_def]
    conv_lhs => arg 2; arg 2; rw [ht]
    simp only [a,rest,List.append_assoc,List.map_append,List.map_cons,List.map_nil]
  exact decide_eq_true (by
    change Vm.slice _ (1+32*(31+j)) 32 = bytesToNats (wordToBytesBE ts[j].value)
    have hz := slice_words he ha
    simpa [Vm.tableBytes] using hz)

variable {n : Counts} {b : VkQuotientBuild}

theorem qvm_consts (i : Inputs) (n : Counts) (b : VkQuotientBuild) :
    Vm.slice (qvm i n b).runtimeBytes (1+32*31) (32*b.consts.length) =
      Vm.tableBytes b.consts := by
  let a := (header i).map Prod.snd
  let rest := List.replicate (n.1-b.consts.length) 0 ++
    (padded "quotient_program" n.2 (PackedProgramCodec.encodeWords b.bytes)).map Prod.snd
  have he : (qvm i n b).constants.map Prod.snd = a ++ b.consts ++ rest := by
    simp [qvm,written,padded,a,rest,Function.comp_def,List.append_assoc]
  exact slice_words he (by simp [a,header_length])

theorem qvm_program (i : Inputs) (h : needed b ≤ n) :
    Vm.slice (qvm i n b).runtimeBytes (1+32*(31+n.1)) b.bytes.size = bytesToNats b.bytes := by
  let a := (header i ++ padded "quotient_const" n.1 b.consts).map Prod.snd
  let cs := PackedProgramCodec.encodeWords b.bytes
  let rest := List.replicate (n.2-cs.length) (0 : Word256)
  have hl : a.length = 31+n.1 := by
    rw [show a = _ from rfl,List.length_map,List.length_append,header_length,
      padded_length (ws := b.consts) _ h.1]
  have he : (qvm i n b).constants.map Prod.snd = a ++ (cs ++ rest) := by
    simp [qvm,written,padded,a,cs,rest,Function.comp_def]
  obtain ⟨ys,hd⟩ := drop_table he hl
  have hc : Vm.tableBytes (cs ++ rest) = Vm.tableBytes cs ++ Vm.tableBytes rest := by
    simp [Vm.tableBytes]
  have hs : (bytesToNats b.bytes).length = b.bytes.size := by simp [bytesToNats]
  rw [Vm.slice,hd,hc,packed_bytes,List.append_assoc,List.append_assoc,List.take_left' hs]

theorem program_capacity (h : needed b ≤ n) : b.bytes.size ≤ 32*n.2 :=
  (wordLenForBytes_le_mul b.bytes.size).trans (Nat.mul_le_mul_left _ h.2)

theorem section_bounds {v : Halo2VerifyingKey} {k p : Nat} (hs : Sections v 31 k p) :
    1 + 32 * (31+k+p) ≤ v.runtimeBytes.size := by
  rw [Midfall.LoweringV2.Halo2VerifyingKey.runtimeBytes_size,hs.size]
  omega

theorem payload_at (i : Inputs) (h : needed b ≤ n) (q : PlannedQuotient)
    (hc : q.build.consts = b.consts) (hb : q.build.bytes = b.bytes)
    (hl : q.program.len = q.build.bytes.size) :
    Vm.PayloadAt (qvm i n b) q 31 (31+n.1) := by
  unfold Vm.PayloadAt
  rw [hl,hc,hb]
  exact ⟨rfl,rfl,le_rfl,h.1,program_capacity h,rfl,section_bounds (qvm_sections i h),
    qvm_consts i n b,qvm_program i h⟩

theorem pinned (i : Inputs) (h : needed b ≤ n) (q : PlannedQuotient)
    (hc : q.build.consts = b.consts) (hb : q.build.bytes = b.bytes)
    (hl : q.program.len = q.build.bytes.size) : Vm.pinned (qvm i n b) q = true :=
  (Vm.pinned_iff ..).mpr ⟨_,_,payload_at i h q hc hb hl⟩


end Vk

#assert_axioms Vk.image [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.table_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.drop_table [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.slice_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.direct_carried [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.qvm_consts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.qvm_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.program_capacity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.section_bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.payload_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.pinned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

