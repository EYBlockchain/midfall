import Midfall.Compiler.Middle.Layout

/-! Split the serialized key image into word lists, then recover all
128-byte fixed and permutation commitments. The fixed points follow
the full constant table, including any quotient data. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {o : CertOut} {l : Vm.Plan}
    {x : SnapXcript r G} {s t u : EvmState} {p q n i : Nat}


open Midfall.LoweringV2.Blocks.EcPairing (readBytes_append)
open Midfall.LoweringV3 (g1WordsBytes fold_bytes_append fold_bytes_length)
open Midfall.LoweringV3.VkClean (bytes_empty_append)
open Opening (fixedBase sigmaBase)

def wordsAt (s : EvmState) (p n : Nat) (ws : List Word256) : Prop :=
  readBytes s.memory p n =
    (ws.foldl (fun a v => ByteArray.append a (wordToBytesBE v)) Bytes.empty).data.toList

def parts (v : G1Words) : List Word256 := [v.xHi,v.xLo,v.yHi,v.yLo]

theorem wordsAt.split {xs ys : List Word256} (h : wordsAt s p n (xs ++ ys)) :
    wordsAt s p (32*xs.length) xs ∧ wordsAt s (p+32*xs.length) (32*ys.length) ys := by
  unfold wordsAt at *
  rw [← fold_bytes_append xs ys] at h
  have hn := congrArg List.length h
  simp only [List.length_append,fold_bytes_length,readBytes,List.length_map,List.length_range] at hn
  rw [hn,readBytes_append] at h
  exact List.append_inj h (by rw [fold_bytes_length]; simp [readBytes])

theorem wordsAt.point {v : G1Words} (h : wordsAt s p 128 (parts v)) :
    bytesAt s p 128 = g1WordsBytes v := by
  simp only [wordsAt,parts,List.foldl_cons,List.foldl_nil,bytes_empty_append] at h
  apply ByteArray.ext
  simp only [bytesAt,h,Array.toArray_toList]
  rfl

theorem wordsAt.nth {vs : List G1Words} {v : G1Words}
    (h : wordsAt s p n (vs.flatMap parts)) (hi : vs[i]? = some v) :
    bytesAt s (p+128*i) 128 = g1WordsBytes v := by
  induction vs generalizing p n i with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨ha,ht⟩ := h.split
    cases i with
    | zero =>
      cases hi
      exact ha.point
    | succ j =>
      change as[j]? = some v at hi
      have hr : bytesAt s (p+128+128*j) 128 = g1WordsBytes v := ih ht hi
      rwa [show p+128+128*j = p+128*(j+1) by omega] at hr

theorem wordsAt.points {vs : List G1Words} {qs : List G}
    (h : wordsAt s p n (vs.flatMap parts)) (hc : vs.map g1WordsBytes = qs.map codec.toEip) :
    g1Stored codec s p qs := by
  intro i Q hi
  have hh := congrArg (fun ys : List Bytes => ys[i]?) hc
  simp only [List.getElem?_map,hi,Option.map_some] at hh
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hh
  exact (h.nth hv).trans he

theorem parts_length (xs : List G1Words) : 32*(xs.flatMap parts).length = 128*xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    change 32*(4+_) = _
    omega

theorem key_points {fixed sigma : Array G}
    (h : bytesAt s (pn l.memory.vkMptr) l.vk.len = l.vk.bytes)
    (hf : l.vk.fixedComms.map g1WordsBytes = fixed.toList.map codec.toEip)
    (hs : l.vk.permutationComms.map g1WordsBytes = sigma.toList.map codec.toEip) :
    g1Stored codec s (fixedBase l) fixed.toList ∧
    g1Stored codec s (sigmaBase l fixed.size) sigma.toList := by
  have hv : wordsAt s (pn l.memory.vkMptr) l.vk.len
      (l.vk.constants.map Prod.snd ++ l.vk.fixedComms.flatMap parts ++
        l.vk.permutationComms.flatMap parts) := by
    have hb := congrArg (fun bs : ByteArray => bs.data.toList) h
    simp only [bytesAt,List.toList_toArray] at hb
    exact hb
  rw [List.append_assoc] at hv
  have hh := hv.split.2
  obtain ⟨ha,hb⟩ := hh.split
  have e := congrArg List.length hf
  simp only [List.length_map,Array.length_toList] at e
  rw [List.length_map] at ha
  rw [List.length_map,parts_length,e] at hb
  exact ⟨ha.points hf,hb.points hs⟩

#assert_axioms wordsAt.split [propext, Quot.sound] native []
#assert_axioms wordsAt.point [propext, Quot.sound] native []
#assert_axioms wordsAt.nth [propext, Quot.sound] native []
#assert_axioms wordsAt.points [propext, Quot.sound] native []
#assert_axioms key_points [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

