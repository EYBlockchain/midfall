import Midfall.Reference.Verdict
import Midfall.Reference.AccumulatorVerdict

/-!
# Midfall.Reference.Accepts: the Rust verifier's full verdict on a call

## Purpose
The right-hand side of the headline theorem (docs/SPEC.md §2.3) in full: the proof part
(`Midfall.Reference.Verdict`), the count of public inputs, and the accumulator part
(`Midfall.Reference.AccumulatorVerdict`), all about the same public inputs. Layer: Reference.
Nothing here mentions Yul, memory or a calldata layout; the generator enters only through its
configuration (the features `F`, the public-input count `ni`, the accumulator encoding `acc`).
Used by `Midfall/Statements.lean` (the headline statements) and `Midfall/Spec/Exclusions.lean`.

## Main definitions
* `Accepts`: some native proof and public inputs are accepted by the Rust verifier, there are
  exactly `ni` public inputs (the count the contract was generated for), the calldata is their
  contract encoding (`repack`), and the accumulator carried in those public inputs passes
  Rust's check.

## Main statements
* `accepts_none_iff`: with no accumulator configured, `Accepts` is `AcceptsProof` with the
  count conjunct `inst.size = ni` added under its existential (not `AcceptsProof` itself, which
  puts no condition on the count).
* `accepts_imp_acceptsProof`: the full verdict implies the proof part.
* `accepts_iff`: the message form, for every hash; the form meant for the algebra stages.

## Proof strategy
`Accepts` is `AcceptsProof` with two more conjuncts under the same existential (the count of
public inputs and the accumulator check), so each statement is the corresponding one of
`Verdict.lean` with those conjuncts carried along.

## Assumptions
None in `Accepts`; the count `ni` is a parameter, fixed by the generator's configuration.
`accepts_iff` needs one codec law, `E.g1.compressedRoundtrip` (the compressed encoding is
canonical: a point read from bytes re-compresses to those bytes), inherited from
`verify_iff_msgs`. Nothing is assumed of the hash.

## References
docs/SPEC.md §2.3; docs/PLAN.md §3, decisions 11, 14 and 29; docs/port-audit.md, review table
"Verdict.lean, Accepts.lean", second pass, findings G1 (the count) and G2 (the read schedule).
Rust: `proofs/solidity-verifier/src/lowering/calldata.rs:116-133` (`encode_calldata`, the
count check); `proofs/solidity-verifier/templates/partials/verifier/VkLoading.yul:103` (the
contract's count check).
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The Rust verifier accepts the call whose calldata is `cd`.**

    There are a native proof `π` and public inputs `inst` such that
    0. there are exactly `ni` public inputs (`inst.size = ni`);
    1. the Rust verifier accepts `π` for `inst` (`verify`, the port of the Rust entry point,
       with the transcript hash `H` as a parameter);
    2. `cd` is the calldata the contract expects for them (`repack`: the messages the verifier
       itself reads from `π`, each in the contract's byte form, then the public inputs);
    3. the accumulator carried in `inst` passes Rust's `Accumulator::check` (`accumulatorOk`;
       `True` when `acc = none`, i.e. when the generator was not given an accumulator encoding).

    In words: Rust's `VerifierBuildInputs::encode_calldata`, for a generator configured with
    `ni` public inputs, succeeds with output `cd` on a proof and public inputs that the Rust
    verifier accepts, and the accumulator check passes. That reading holds when the kinds of
    the verifier's reads are the generator's proof layout (audit finding G2), which this
    definition does not state: `repack` encodes the verifier's own reads. Conjunct 0 is the
    count check of
    `encode_calldata` (`proofs/solidity-verifier/src/lowering/calldata.rs:116-133`:
    `if instances.len() != self.num_instances { return Err(…) }`); the generated contract checks
    the same count on chain (`eq(<ni>, calldataload(NUM_INSTANCE_CPTR))`). The native verifier
    itself accepts any count, so without conjunct 0 a proof verified for another number of
    public inputs would satisfy the verdict while the contract rejects it.

    `F` holds the verifier features the contract was generated for, `ni` the number of public
    inputs and `acc` the accumulator encoding it was generated for. All three come from the
    generator's input; in particular `ni` is part of the generator's configuration and is not
    read from the verifying key.

    The checks are about the same `inst`: the existential is shared. -/
def Accepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)),
    inst.size = ni ∧
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ∧
    repack (Gₜ := Gₜ) E H F vk inst π = some cd ∧
    accumulatorOk E params vk acc inst

/-- With no accumulator configured the full verdict is the proof part with the count check.

    * Statement: `Accepts … ni none cd` holds exactly when there are a native proof `π` and
      public inputs `inst` with `inst.size = ni`, `verify` accepting `π` for `inst`, and
      `repack` giving `cd`: the body of `AcceptsProof` with the count conjunct added.
    * No hypothesis.
    * Does not say: that `Accepts … ni none cd` is `AcceptsProof … cd`. That equivalence is
      false: `AcceptsProof` puts no condition on the number of public inputs, so it also holds
      on the conversion of a proof verified for another count. Only the forward direction
      survives, as `accepts_imp_acceptsProof`.
    * Used by: nothing in the tree at present; it is the verdict for generated contracts
      without an accumulator, such as the Nightfall ones. -/
theorem accepts_none_iff (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (cd : Bytes) :
    Accepts E H F params vk ni none cd ↔
      ∃ (π : Bytes) (inst : Array (Fr p)),
        inst.size = ni ∧
        verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ∧
        repack (Gₜ := Gₜ) E H F vk inst π = some cd := by
  constructor
  · rintro ⟨π, inst, hn, hv, hr, -⟩
    exact ⟨π, inst, hn, hv, hr⟩
  · rintro ⟨π, inst, hn, hv, hr⟩
    exact ⟨π, inst, hn, hv, hr, accumulatorOk_none E params vk inst⟩

/-- The full verdict implies the proof part, whatever accumulator and count are configured.
    The converse fails: `AcceptsProof` does not check the number of public inputs. -/
theorem accepts_imp_acceptsProof (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes)
    (h : Accepts E H F params vk ni acc cd) : AcceptsProof (Gₜ := Gₜ) E H F params vk cd := by
  obtain ⟨π, inst, -, hv, hr, -⟩ := h
  exact ⟨π, inst, hv, hr⟩

/-- **The full verdict in message form**, for every hash.

    * Statement: the Rust verifier accepts the call exactly when there are public inputs `inst`
      and a message list `ms` such that there are `ni` public inputs, `ms` is what the verifier
      reads from some native proof, the message-level verifier `verifyMsgs` accepts `ms`, `cd`
      is the contract encoding of `ms` and `inst`, and the accumulator in `inst` passes Rust's
      check.
    * Hypothesis `hc`: the compressed encoding is canonical; it is the hypothesis of
      `verify_iff_msgs`, where it makes the messages read from `π` re-serialise to `π`.
      Nothing is assumed of `H`.
    * Does not say: that `π`, `ms` or `inst` is determined by `cd`.
    * Used by: nothing in the tree at present; meant for the algebra theorem, whose stages
      speak of messages and never of native bytes. -/
theorem accepts_iff (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) (hc : E.g1.compressedRoundtrip) :
    Accepts E H F params vk ni acc cd ↔
      ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
        inst.size = ni ∧
        readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () ∧
        cd = calldataOf E.g1 ms (inst.toList.map frWord) ∧
        accumulatorOk E params vk acc inst := by
  -- Strategy: as `acceptsProof_iff`, through `verify_iff_msgs`; the count and accumulator
  -- conjuncts are about `inst` only and are carried across unchanged.
  constructor
  · rintro ⟨π, inst, hn, hv, hr, ha⟩
    obtain ⟨ms, hms, hok⟩ := (verify_iff_msgs (Gₜ := Gₜ) E H F params vk inst π hc).mp hv
    refine ⟨π, inst, ms, hn, hms, hok, ?_, ha⟩
    simp only [repack, hms, Option.map_some, Option.some.injEq] at hr
    exact hr.symm
  · rintro ⟨π, inst, ms, hn, hms, hok, rfl, ha⟩
    refine ⟨π, inst, hn, ?_, ?_, ha⟩
    · exact (verify_iff_msgs (Gₜ := Gₜ) E H F params vk inst π hc).mpr ⟨ms, hms, hok⟩
    · simp only [repack, hms, Option.map_some]

end Midfall.Reference
