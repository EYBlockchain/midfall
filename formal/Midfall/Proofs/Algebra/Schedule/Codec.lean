import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# Midfall.Proofs.Algebra.Schedule.Codec: why the codec law `ofCompressed_toCompressed` is needed

## Purpose
`G1CodecLaws` asks that decoding the 48-byte compressed form of a point give the point. This file
is the reason for that law (PLAN §3 decision 75, approved by the user): it does not follow from the
seven others, and without it the second schedule fact is false. Algebra layer (docs/SPEC.md §3).

**What it means for `Statements.Algebra`.** Points reach the contract in the 128-byte form, which
the codec below leaves unchanged, so what the contract accepts is the same with both codecs. The
Rust verifier reads points from the 48-byte form and never reads `B` with the changed codec, so it
rejects all calldata that contains `B`. The statement for both codecs would be a contradiction as
soon as one accepted call contains `B`. This was proved in Lean on 2026-12-22 for the statement
before the law was added (`not_algebra_of_accepted_call`); the proof is not kept, because the
statement it refutes is no longer the one in `Midfall/Statements.lean`.

## Main definitions
* `mergeCodec c A B`: the codec `c`, except that the compressed form of `B` is that of `A`, and
  that `B` is never decoded from a compressed form.
* `mergeEnv E B`: the environment `E` with the codec `mergeCodec E.g1 1 B`.

## Main statements
* `mergeCodec_otherLaws`: the changed codec satisfies the seven other laws when `c` does.
* `mergeCodec_not_encoderFirst`: it does not satisfy `ofCompressed_toCompressed`.
* `not_schedWire_mergeCodec`: the second schedule fact fails for it, on every list that contains
  `B` and on which the message-level run succeeds.

## Proof strategy
The verifier reads points by decoding compressed forms. With the changed codec it never reads `B`,
on any proof bytes, so it cannot read back a list that contains `B`.

## Assumptions
None beyond the hypotheses of the theorems.

## References
docs/SPEC.md §2.6; `Midfall/Spec/Assumptions/Codec.lean` (the laws, two degenerate codecs, and one
that satisfies all laws); Rust: `proofs/src/transcript/implementors.rs:280-312` (what is absorbed
and what is transmitted for a point).
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

/-! ### The codec that loses one point -/

/-- **A codec that loses the point `B`**: it writes `A` where it should write the compressed form of
    `B`, and rejects the compressed form of `B` when it reads. The 128-byte form is unchanged. -/
def mergeCodec {G : Type} [DecidableEq G] (c : G1Codec G) (A B : G) : G1Codec G :=
  { c with
    toCompressed := fun Q => c.toCompressed (if Q = B then A else Q)
    ofCompressed? := fun b => (c.ofCompressed? b).bind fun Q => if Q = B then none else some Q }

/-- The changed codec never decodes a compressed form to `B`. -/
theorem mergeCodec_never {G : Type} [DecidableEq G] (c : G1Codec G) (A B : G) (b : Bytes) :
    (mergeCodec c A B).ofCompressed? b ≠ some B := by
  intro h
  obtain ⟨R, -, hR⟩ := Option.bind_eq_some_iff.mp h
  split at hR
  · cases hR
  · rename_i hne
    cases hR
    exact hne rfl

/-- **The changed codec satisfies the seven other laws.** The decoder-first law for the compressed
    form starts from accepted bytes; the accepted bytes decode to points other than `B`, for which
    nothing has changed. -/
theorem mergeCodec_otherLaws {G : Type} [Group G] [DecidableEq G] {c : G1Codec G} (A B : G)
    (h : G1CodecLaws c) :
    let c' := mergeCodec c A B
    c'.eipRoundtrip ∧ c'.compressedRoundtrip ∧ (∀ Q, c'.ofEip? (c'.toEip Q) = some Q) ∧
      (∀ Q, Q ≠ 1 → ∃ x y : Nat, x < pBase ∧ y < pBase ∧ ¬ (x = 0 ∧ y = 0) ∧ c'.toEip Q =
        natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++ natToBytesBE y 48) ∧
      c'.toEip 1 = natToBytesBE 0 128 ∧ (∀ Q, (c'.toCompressed Q).size = g1CompressedWidth) ∧
      (∀ Q, (c'.toEip Q).size = g1EipWidth) := by
  refine ⟨h.eipRoundtrip, ?_, h.ofEip_toEip, h.eipShape, h.toEip_one,
    fun _ => h.compressedWidth _, h.eipWidth⟩
  intro b Q hQ
  obtain ⟨R, hR, hif⟩ := Option.bind_eq_some_iff.mp hQ
  split at hif
  · cases hif
  · rename_i hne
    cases hif
    show c.toCompressed (if Q = B then A else Q) = b
    rw [ite_eq_right hne]
    exact h.compressedRoundtrip _ _ hR

/-- **The law `ofCompressed_toCompressed` does not follow from the seven others**: the changed codec
    satisfies them (`mergeCodec_otherLaws`) and not this one. -/
theorem mergeCodec_not_encoderFirst {G : Type} [DecidableEq G] (c : G1Codec G) (A B : G) :
    ¬ ∀ Q : G, (mergeCodec c A B).ofCompressed? ((mergeCodec c A B).toCompressed Q) = some Q :=
  fun h => mergeCodec_never c A B _ (h B)

/-! ### What the verifier reads with it -/

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

open Classical in
/-- The environment `E` with the codec that loses `B`; it writes the identity instead. -/
noncomputable def mergeEnv (E : VerifierEnv p G₁ G₂ Gₜ) (B : G₁) : VerifierEnv p G₁ G₂ Gₜ :=
  { E with g1 := mergeCodec E.g1 1 B }

/-- Every element of a successful map comes from an element of the list. -/
theorem mem_of_mapM {α β : Type} {f : α → Option β} {l : List α} {bs : List β}
    (h : l.mapM f = some bs) {b : β} (hb : b ∈ bs) : ∃ a, f a = some b := by
  induction l generalizing bs with
  | nil => rw [List.mapM_nil] at h; cases h; cases hb
  | cons a l ih =>
      rw [List.mapM_cons] at h
      obtain ⟨b', hb', h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs', hbs', h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, hb'⟩
      · exact ih hbs' hb

/-- **`B` is in no decoded log**, whatever was read. -/
theorem merge_not_mem {E : VerifierEnv p G₁ G₂ Gₜ} {B : G₁} {recs : List (Nat × Bytes)}
    {ms : List (Msg (Fr p) G₁)} (h : recs.mapM (logDispatch (mergeEnv E B)) = some ms) :
    Msg.g1 B ∉ ms := by
  intro hB
  obtain ⟨r, hr⟩ := mem_of_mapM h hB
  unfold logDispatch at hr
  split at hr
  · obtain ⟨Q, hQ, he⟩ := Option.map_eq_some_iff.mp hr
    cases he
    classical exact mergeCodec_never E.g1 1 B _ hQ
  · split at hr
    · obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.mp hr
      cases he
    · cases hr

/-- **The second schedule fact is false without that law.** Take the changed codec,
    any list of kinds, and any message list of these kinds that contains `B` and on which the
    message-level run succeeds: the verifier does not read this list from its wire bytes, because
    it never reads `B`. The corpus test exhibits such a list (`mergeChecks` in
    `test/corpus/ScheduleMain.lean`). -/
theorem not_schedWire_mergeCodec {E : VerifierEnv p G₁ G₂ Gₜ} {B : G₁} {H : Hash} {F : Features}
    {vk : VerifyingKey (Fr p) G₁} {K : List WireSlot} {inst : Array (Fr p)}
    {ms : List (Msg (Fr p) G₁)} {g : DualMSM (Fr p) G₁ G₂ Gₜ} (hk : ms.map Msg.slot = K)
    (hB : Msg.g1 B ∈ ms) (hg : prepareMsgs (Gₜ := Gₜ) (mergeEnv E B) H F vk inst ms = .ok g) :
    ¬ SchedWire (mergeEnv E B) H F vk K := by
  intro h
  obtain ⟨_, _, -, -, hmap⟩ := (readMsgs_eq_some_iff _ H F vk inst _ ms).mp (h inst ms g hk hg)
  exact merge_not_mem hmap hB

end Midfall.Reference.Schedule
