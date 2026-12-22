import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.Entry.KeyWords
import Midfall.Proofs.Algebra.Stages.TranscriptVAlgebra
import Midfall.Proofs.Payload

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Key: the payload holds the typed key

## Purpose
After the key load the region `vk` of the contract's memory holds the words that the generator
printed. The later sections read there the roots of unity, the points and the commitments of the
key. This file proves that every one of these words is the word of the value of the typed key, the
one that the Reference verifier is run with (`RepKey`). Layer: algebra (SPEC §10), part 1, group WE
of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `Entry.keyLens_of_plan`: the pieces of the payload have the lengths of the plan.
* `Entry.generator_words`: the four printed words of the generator are the words of its 128 bytes.
* `repKey_of_payload`: **the payload holds the typed key**.
* `RepKey.of_vk`: `RepKey` looks at the region `vk` only.

## Proof strategy
A slot of `vk` is a word of the payload, which is a word of the generator's list
(`payload_wordFrom`); `Entry/KeyWords.lean` says which one. What is left for each field is that the
word of the list is the word of the typed value: by definition for the numbers, by `Decodes` for the
points, by `mapG` for the commitments. The number of commitments is the plan's, by the planner's
checks. The length of the encoding of minus the secret's point is found from the length of the whole
payload: all other pieces have known lengths.

## Assumptions
`Decodes`, a hypothesis: the raw input of the generator is the encoding of the typed key and of the
typed parameters.

## Not covered
The key's `barycentricWeight`: it is not in the payload. See `weight_of_plan`.

## References
`Midfall/Gen/Plan/Key.lean`; `Midfall/Spec/Input.lean` (`Decodes`); Rust
`proofs/solidity-verifier/src/lowering/vk.rs:36-160`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Store)
open Midfall.Gen (Plan QuotientSizes QuotientCode KeyPlan wordsOf wordAt g1Bytes keyChecks)
open Midfall.Proofs.Algebra (wd)

namespace Entry

/-! ### The lengths of the pieces -/

/-- **The pieces of the payload have the lengths of the plan.** The checks on the shape of the key
    give the sizes of the points and the number of fixed commitments; that the verifier and the
    generator count alike gives the number of the permutation's commitments; and the payload's total
    length then leaves 8 words for minus the secret's point. -/
theorem keyLens_of_plan {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
    {name : String} {K : KeyPlan} (hp : Plan.of I z = .ok p) (hK : p.keyPlan c name = .ok K) :
    KeyLens p c := by
  have h := checked_of_plan hp
  obtain ⟨-, hlen, -, hc, hq⟩ := keyPlan_words hK
  have k := h.key
  have hin := h.input
  have hf : p.protocol.fixedColumns = I.vk.cs.numFixedColumns := by rw [h.protocol]; rfl
  have hpc : p.protocol.permColumns = I.vk.cs.permutation.columns.size := by rw [h.protocol]; rfl
  subst hin
  have e1 : p.input.vk.fixedCommitments.size = p.protocol.fixedColumns := k.fixed.trans hf.symm
  have e2 : p.input.vk.permutation.commitments.size = p.protocol.permColumns :=
    h.counts.2.1.trans hpc.symm
  have s1 : ∀ b ∈ p.input.vk.fixedCommitments.toList, b.size = 128 :=
    fun b hb => k.fixedSize b (Array.mem_toList_iff.mp hb)
  have s2 : ∀ b ∈ p.input.vk.permutation.commitments.toList, b.size = 128 :=
    fun b hb => k.permSize b (Array.mem_toList_iff.mp hb)
  refine ⟨k.srs.1, ?_, hc, hq, e1, s1, e2, s2⟩
  rw [keyWords_eq] at hlen
  have n1 : (numbers p c.certHash).length = 12 := rfl
  have n2 : g1GeneratorWords.length = 4 := rfl
  have n3 : p.layout.payloadWords = 32 + p.quotient.consts + p.quotient.programWords +
    4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
  have n4 : p.quotient.programWords = (p.quotient.len + 31) / 32 := rfl
  simp only [List.length_append, n1, n2, n3, n4, wordsOf_length p.input.srs.g2,
    wordsOf_length c.program, k.srs.1, hc, hq, points_length _ s1, points_length _ s2,
    Array.length_toList, e1, e2] at hlen
  have n5 : (2 * g1Bytes + 31) / 32 = 8 := rfl
  omega

/-- **The printed words of the generator of `G₁` are the words of its 128 bytes.** A computation on
    the four numbers. -/
theorem generator_words : ∀ j < 4, ∃ w, g1GeneratorWords[j]? = some w ∧
    wordFrom g1GeneratorEip.data.toList (32 * j) = BitVec.ofNat 256 w := by
  intro j hj
  rw [← word_wordAt]
  interval_cases j <;> exact ⟨_, rfl, by decide +kernel⟩

end Entry

open Entry

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {vk : VerifyingKey (Fr r) G₁}
  {params : ParamsVerifierKZG G₁ G₂} {I : GenInput} {z : QuotientSizes} {p : Plan}
  {c : QuotientCode}

/-- An encoded commitment of the raw key, by its number: the encoding of the typed commitment. -/
theorem Entry.mapped_at {G : Type} (f : G → Bytes) {A : Array Bytes} {B : Array G}
    (h : A = B.map f) {i : ℕ} (hi : i < A.size) (d : G) :
    A.toList[i]? = some (f (B.getD i d)) := by
  subst h
  have hB : i < B.size := by simpa using hi
  simp [Array.getD_eq_getD_getElem?, hB]

/-- **The payload holds the typed key.**

    In words: if the region `vk` holds the words of the payload that the planner made (`hσ`), and
    the raw input is the encoding of the typed key and parameters (`hd`), then every word of the
    region is the word of its typed value: the numbers of the header, the roots of unity, the
    points, the quotient's constants and program, and the commitments.

    It says nothing on the key's `barycentricWeight`, which is not in the payload. -/
theorem repKey_of_payload (hp : Plan.of I z = .ok p) (hd : Decodes E c₂ I vk params)
    {name : String} {K : KeyPlan} (hK : p.keyPlan c name = .ok K) (σ : Store)
    (hσ : ∀ i < p.layout.payloadWords, σ (.mem "vk" i) = wordFrom K.runtime.tail (32 * i)) :
    RepKey E.g1 c₂ P.g₁ params p vk c σ := by
  have h := keyLens_of_plan hp hK
  have hin := (checked_of_plan hp).input
  have hpr := (checked_of_plan hp).protocol
  have hv : p.input.vk = vk.mapG E.g1.toEip := by rw [hin]; exact hd.key
  -- A slot of `vk` is a word of the list.
  have at' : ∀ {i w : ℕ}, (p.keyWords c)[i]? = some w →
      σ (.mem "vk" i) = BitVec.ofNat 256 w := by
    intro i w hi
    rw [hσ i (by rw [← (keyPlan_words hK).2.1]; exact (List.getElem?_eq_some_iff.mp hi).1),
      payload_wordFrom hK hi]
  have num : ∀ {j w : ℕ}, (numbers p c.certHash)[j]? = some w →
      σ (.mem "vk" j) = BitVec.ofNat 256 w := fun hj => at' (KeyLens.number hj)
  have hdom : p.input.vk.domain = vk.domain := by rw [hv]; rfl
  have hk : p.protocol.k = vk.domain.k := by rw [hpr, ← hin, ← hdom]; rfl
  have hpt : ∀ {b : Bytes} {i j : ℕ}, (p.keyWords c)[i]? = some (wordAt b j) →
      σ (.mem "vk" i) = wordFrom b.data.toList (32 * j) := fun hi => by
    rw [at' hi, word_wordAt]
  have hb : p.layout.challengeMptr = p.layout.vkMptr + 32 * (32 + p.quotient.consts +
    p.quotient.programWords + 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns) := rfl
  have hpm : p.layout.permCommsBase p.protocol.permColumns =
    p.layout.challengeMptr - 128 * p.protocol.permColumns := rfl
  have hfx : ∀ i, p.fixedCom i = p.layout.permCommsBase p.protocol.permColumns -
    128 * p.protocol.fixedColumns + 128 * i := fun _ => rfl
  exact
    { nInv := (num (j := 3) rfl).trans (by rw [hdom, hk]; rfl)
      omega := (num (j := 4) rfl).trans (by rw [hdom]; rfl)
      omegaInvToL := (num (j := 6) rfl).trans (by rw [hdom, powVartime_eq]; rfl)
      digest := (num (j := 0) rfl).trans (by rw [hv]; rfl)
      numInstances := num (j := 1) rfl
      k := (num (j := 2) rfl).trans (by rw [hdom, hk])
      omegaInv := (num (j := 5) rfl).trans (by rw [hdom]; rfl)
      acc := fun j hj => by
        refine (num (j := 7 + j) (w := (p.input.config.accumulator.map fun e =>
          [1, e.offset, e.numLimbs, e.numLimbBits].getD j 0).getD 0) ?_)
        interval_cases j <;> rfl
      certHash := num (j := 11) rfl
      g1Base := fun j hj => by
        obtain ⟨w, h1, h2⟩ := generator_words j hj
        rw [ptWord, ← hd.g1Base, h2]
        exact at' (KeyLens.g1 h1)
      g2 := fun j hj => by
        rw [← hd.g2, ← hin]
        exact hpt (h.g2_at hj)
      negSG2 := fun j hj => by
        rw [← hd.negSG2, ← hd.sG2, ← hin]
        exact hpt (h.neg_at hj)
      consts := fun j hj => at' (h.consts_at (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h.consts]; exact hj)]
        rfl))
      program := fun j hj => hpt (h.program_at hj)
      fixed := fun i hi j hj => by
        have ha := h.fixed_at hj (mapped_at E.g1.toEip (B := vk.fixedCommitments)
          (by rw [hv]; rfl) (by rw [h.fixed]; exact hi) P.g₁)
        have hx : vkIx p (p.fixedCom i) + j =
            32 + p.quotient.consts + p.quotient.programWords + (4 * i + j) := by
          unfold vkIx
          rw [hfx, hpm, hb]
          omega
        rw [hx]
        exact hpt ha
      perm := fun i hi j hj => by
        have ha := h.perm_at hj (mapped_at E.g1.toEip (B := vk.permutation.commitments)
          (by rw [hv]; rfl) (by rw [h.perm]; exact hi) P.g₁)
        have hx : vkIx p (p.layout.permCommsBase p.protocol.permColumns + g1Bytes * i) + j =
            32 + p.quotient.consts + p.quotient.programWords + 4 * p.protocol.fixedColumns +
              (4 * i + j) := by
          unfold vkIx
          rw [hpm, hb, show g1Bytes = 128 from rfl]
          omega
        rw [hx]
        exact hpt ha }

end

/-- **`RepKey` looks at the region `vk` only**: a store that agrees there holds the key too. So
    every section that does not write the key keeps `RepKey`. -/
theorem RepKey.of_vk {G₁ G₂ : Type} [Inv G₂] {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {gen : G₁}
    {params : ParamsVerifierKZG G₁ G₂} {p : Plan} {vk : VerifyingKey (Fr r) G₁} {c : QuotientCode}
    {σ σ' : Store} (e : ∀ i, σ' (.mem "vk" i) = σ (.mem "vk" i))
    (hk : RepKey g1 c₂ gen params p vk c σ) : RepKey g1 c₂ gen params p vk c σ' where
  nInv := (e _).trans hk.nInv
  omega := (e _).trans hk.omega
  omegaInvToL := (e _).trans hk.omegaInvToL
  digest := (e _).trans hk.digest
  numInstances := (e _).trans hk.numInstances
  k := (e _).trans hk.k
  omegaInv := (e _).trans hk.omegaInv
  acc := fun j hj => (e _).trans (hk.acc j hj)
  certHash := (e _).trans hk.certHash
  g1Base := fun j hj => (e _).trans (hk.g1Base j hj)
  g2 := fun j hj => (e _).trans (hk.g2 j hj)
  negSG2 := fun j hj => (e _).trans (hk.negSG2 j hj)
  consts := fun j hj => (e _).trans (hk.consts j hj)
  program := fun j hj => (e _).trans (hk.program j hj)
  fixed := fun i hi j hj => (e _).trans (hk.fixed i hi j hj)
  perm := fun i hi j hj => (e _).trans (hk.perm i hi j hj)

end Midfall.Proofs.Algebra.Stages
