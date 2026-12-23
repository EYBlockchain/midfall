import Midfall.Proofs.Algebra.Stages.Garbage.MsmPoints

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Msm: the multiplication of one pair, on any 128 bytes

## Purpose
What the honest precompile `0x0c` answers to one pair whose first 128 bytes are anything. The
contract relies on the failure half: the multiplication is its check that a decoded point is in the
group. Layer: algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `msm1_answer`: **the answer is `s · Q` if the bytes are the form of `Q`, and the call fails if
  they are the form of no element.**

## Proof strategy
Value: the bytes are `toEip Q` (`eipRoundtrip`), and `g1MsmOutput_pairs` gives the answer for a list
with one pair. Failure: if the call answered, `msm_points` with one pair would give an element with
these words, and the codec reads an element's form back (`ofEip_toEip`).

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds` (`g1Msm1`, `g1Decodes`, `g1Valid`) and `G1CodecLaws`, as
hypotheses.

## Not covered
Several pairs: `msm_answer` (`Opening/CallsWords.lean`).

## References
EIP-2537, "ABI for G1 MSM"; `Midfall/Spec/Externals.lean` (`g1MsmRelation`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Yul
open Midfall.Ir (Precompiles)
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes Midfall.Proofs.Algebra

section Msm
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The multiplication of one pair, on any 128 bytes.**

    In words: ask the honest precompile `0x0c` for `s` times the point with the bytes `b`. If `b` is
    the form of a group element `Q`, the answer is the form of `s·Q`. If it is not, the call fails:
    also for a point of the curve outside the subgroup, which `G1` does not have.

    This is why the contract sends each decoded point through a multiplication, even by 1: the
    failure is the check that the Reference's reader makes with `ofEip?`. Used by `msm_call`. -/
theorem msm1_answer (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (b : Bytes) (hb : b.size = g1Bytes) (s : Fr r) :
    Pc (BitVec.ofNat 256 0x0c) (b ++ frToInputBE s).data.toList =
      (g1.ofEip? b).map fun Q => (g1.toEip (gsmul s Q)).data.toList := by
  have hb' : b.data.toList.length = 32 * 4 := hb
  have hs' : (frToInputBE s).size = 32 := Midfall.Lowering.natToBytesBE_size _ _
  have hs : (frToInputBE s).data.toList.length = 32 := (Array.length_toList).trans hs'
  have hl : (b ++ frToInputBE s).data.toList = b.data.toList ++ (frToInputBE s).data.toList := by
    simp
  cases h : g1.ofEip? b with
  | some Q =>
      have ho := g1MsmOutput_pairs hH hc [(Q, s)] (by simp)
      have hp := g1MsmPairs_frame hc [(Q, s)] (by simp)
      have hf : g1MsmFrame ([(Q, s)].map fun q => (g1.toEip q.1, frToInputBE q.2)) =
          b ++ frToInputBE s := by
        rw [← hc.eipRoundtrip b Q h, List.map_singleton, frame_cons]
        show _ ++ (_ ++ Bytes.empty) = _
        rw [show Bytes.empty = ByteArray.empty from rfl, ByteArray.append_empty]
      rw [hf] at ho hp
      refine (honest_output hP (rel := g1MsmRelation) (by simp [honestRelations]) _
        (.inr (.inr (.inl ⟨rfl, ?_, 1, ?_⟩))) ?_ ho).trans ?_
      -- 160 bytes: one record
      · rw [hl, List.length_append, hb', hs]; omega
      · rw [hl, List.length_append, hb', hs]; rfl
      · show g1MsmValidInput _ = true
        rw [g1MsmValidInput, hp]
        exact msmPairs_valid hH _
      · simp
  | none =>
      rw [Option.map_none]
      by_contra hn
      obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.mp hn
      let f : ℕ → U256 := fun j => wordFrom (b ++ frToInputBE s).data.toList (32 * j)
      have hw : wordsBytes f 5 = (b ++ frToInputBE s).data.toList :=
        wordsBytes_of_words _ 5 f (by rw [hl, List.length_append, hb', hs]) fun _ _ => rfl
      rw [← hw] at ho
      obtain ⟨Q, hQ⟩ := msm_points hP hH 1 f out ho 0 (by omega)
      have h1 : wordsBytes f 4 = (g1.toEip Q).data.toList :=
        wordsBytes_pt hc Q f fun j hj => by simpa using hQ j hj
      have h2 : b.data.toList = (g1.toEip Q).data.toList := by
        rw [← h1]
        have h3 := wordsBytes_add f 4 1
        rw [hw, hl] at h3
        exact (List.append_inj h3 (by rw [hb', wordsBytes_length])).1
      have h4 : b = g1.toEip Q := ByteArray.ext (Array.toList_inj.mp h2)
      rw [h4, hc.ofEip_toEip] at h
      cases h

end Msm

end Midfall.Proofs.Algebra.Stages
