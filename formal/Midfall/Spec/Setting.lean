import Midfall.Spec.Exclusions
import Midfall.Spec.Input
import Midfall.Spec.Precompiles

/-!
# Midfall.Spec.Setting: the mathematics a statement is about, in one record

## Purpose
`Algebra`, `CertifiedGenerator` and `SoundDespiteFailures` (`Midfall/Statements.lean`) speak of the
same abstract objects: three groups with a pairing, how points are written as bytes, a verifying key
and a setup. They also assume the same six facts about them. Both lists are here, once, so that a
statement can say `S : Setting` and `S.Faithful I P`. Layer: the statements (SPEC §3).

**Trusted: a reviewer must read this file.** It has names for things defined elsewhere, and nothing
new. Unfolding the names gives the statements as they were written before (PLAN §3 decision 99).

## Main definitions
* `Setting`: the groups, the pairing, the point formats, the key and the setup.
* `Setting.Faithful`: **the six assumptions that tie a setting to an input and to a chain.**
* `Setting.RustAccepts`: the Rust verifier accepts what a calldata carries.
* `Setting.LookupZeroDenominator`, `Setting.EvalChallengeInDomain`, `Setting.AccPairingCancels`:
  the events A1, A2 and A3. `Setting.Excluded`: one of the three.

## Main statements
* `Setting.rustAccepts_of_evalChallengeInDomain`: A2 is about proofs that Rust accepts. This is why
  the security statement does not exclude it.

## Proof strategy
Not applicable: the one theorem is that of `Midfall.Spec.Exclusions`.

## Assumptions
None is made here. `Faithful` is a hypothesis of the statements that use it.

## Not covered
**That a faithful setting exists.** If there were none, the statements that assume one would be
true and empty. The library proves that there is one (`Midfall.Witness.exists_faithful`) for every
input that satisfies `Midfall.Witness.RealPoints`: its commitments are points of the first group
that the precompiles accept (on the curve and of order `r`), its `g2` is such a point of the second
group other than infinity, and its `sG2` is a multiple of `g2`, as in every setup. That is more than
"points of the curves", and the last condition cannot be computed from the input. The setting has
the real groups and a pairing defined from discrete logarithms, not the one that the precompile
computes; its precompiles are the byte model itself, so the theorem is no evidence that a real
chain's precompiles are honest. **That the real pairing satisfies the assumptions** is trusted.

## References
SPEC §2.3 (the reference side), §2.5 (the events), §2.6 (the assumptions); ADR 0004 (abstract
groups); PLAN §3 decision 99.
-/
set_option autoImplicit false

namespace Midfall.Spec
open Midfall.Halo2 Midfall.Assumptions
open Midfall.Ir (Precompiles)

/-- **The mathematics that the Rust verifier works in**: three groups of prime order `r` with a
    bilinear, non-degenerate pairing, the way their points are written, one verifying key and one
    KZG setup.

    Everything here is a parameter. A statement for every `S : Setting` holds for BLS12-381 because
    it holds for all groups; what makes a setting the right one for a given input and chain is
    `Setting.Faithful`.

    The instance fields say that the groups are groups of order `r`, that `r` acts on them as the
    scalar field does, and that there is a pairing. The order of the fields is that of the arguments
    of the Reference's functions. -/
structure Setting where
  /-- The group of the commitments and of the proof's points. -/
  {G₁ : Type}
  /-- The group of the setup's other points. -/
  {G₂ : Type}
  /-- The group in which the pairing takes its values. -/
  {Gₜ : Type}
  [group₁ : Group G₁] [group₂ : Group G₂] [groupₜ : Group Gₜ]
  [order₁ : PrimeOrderWith G₁ r] [order₂ : PrimeOrderWith G₂ r] [orderₜ : PrimeOrderWith Gₜ r]
  [module₁ : Module (ZMod r) (Additive G₁)] [module₂ : Module (ZMod r) (Additive G₂)]
  [moduleₜ : Module (ZMod r) (Additive Gₜ)] [pairing : AdmissiblePairing G₁ G₂ Gₜ]
  /-- What the Reference is a function of: the format of the points of `G₁`, the constants of the
      scalar field, the switch for dummy queries. -/
  E : VerifierEnv r G₁ G₂ Gₜ
  /-- The format of the points of `G₂`. -/
  c₂ : G2Enc G₂
  /-- The verifying key. -/
  vk : VerifyingKey (Fr r) G₁
  /-- The setup of the polynomial commitments, as the verifier needs it. -/
  params : ParamsVerifierKZG G₁ G₂
  /-- The pairing check on bytes: which lists of pairs of points have the product 1. The model of
      the precompile `0x0f` asks it. -/
  product : Midfall.Yul.PairingProduct

attribute [instance] Setting.group₁ Setting.group₂ Setting.groupₜ Setting.order₁ Setting.order₂
  Setting.orderₜ Setting.module₁ Setting.module₂ Setting.moduleₜ Setting.pairing

namespace Setting

/-- **What must be true outside Lean for a statement to speak about a real contract**: the setting
    `S` is the one that the generator's input `I` describes, and the precompiles `P` of the chain
    compute in it. Each field is defined, with its reasons, where its type says. -/
structure Faithful (S : Setting) (I : GenInput) (P : Precompiles) : Prop where
  /-- The Reference runs with dummy queries off (SPEC §2.3). With them on, the Rust verifier reads a
      different proof from the one the generator plans. -/
  noDummies : S.E.dummyQueries = false
  /-- The Reference runs with Rust's field constants and Rust's `F::DELTA` (PLAN §3 decision 68).
      The setting leaves them open, and the contract contains one `DELTA`. -/
  constants : RustConstants S.E
  /-- The bytes in the input encode the key and the setup of the setting. -/
  input : Decodes S.E S.c₂ I S.vk S.params
  /-- The laws of the format of the points of `G₁`, in both forms (128 bytes in calldata, 48 bytes
      in a native proof): decoding an encoding gives the point back, the identity is 128 zero bytes,
      an encoding has the shape EIP-2537 asks for. Without the law for the 48-byte form `Algebra` is
      false for a format that loses a point (PLAN §3 decision 75). -/
  codec : G1CodecLaws S.E.g1
  /-- On inputs of the shapes that the contract sends (`SentByContract`), the precompiles are the
      byte-level model of EIP-2537 and EIP-198, which asks `S.product` for the pairing check. -/
  honest : HonestPrecompiles P S.product
  /-- On encodings of points, that model computes the operations of the groups and the pairing. -/
  curve : Eip2537.Holds S.E.g1 S.c₂ S.product

variable (S : Setting) (H : Halo2.Hash) (I : GenInput) (cd : Bytes)

/-- **The Rust verifier accepts what the calldata `cd` carries**: there is a native proof with the
    input's number of public inputs that `verify` accepts, whose conversion to calldata is `cd`, and
    whose accumulator, if the input has one, passes its pairing check (`Reference.Accepts`). -/
def RustAccepts : Prop :=
  Reference.Accepts S.E H (Features.of I.render) S.params S.vk I.ni I.config.accumulator cd

/-- **A1**: on the proof that `cd` carries, the denominator of a lookup is zero. The Rust verifier
    panics; the contract may accept (`Reference.LookupZeroDenominator`). -/
def LookupZeroDenominator : Prop :=
  Reference.LookupZeroDenominator (Gₜ := S.Gₜ) S.E H (Features.of I.render) S.vk I.ni cd

/-- **A2**: the Rust verifier accepts the proof, and its evaluation challenge satisfies `x ^ n = 1`.
    The contract rejects it (`Reference.EvalChallengeInDomain`). -/
def EvalChallengeInDomain : Prop :=
  Reference.EvalChallengeInDomain S.E H (Features.of I.render) S.params S.vk I.ni
    I.config.accumulator cd

/-- **A3**: the proof's pairing check and the accumulator's both fail, and the one batched check of
    the contract holds (`Reference.AccPairingCancels`). -/
def AccPairingCancels : Prop :=
  Reference.AccPairingCancels S.E H (Features.of I.render) S.params S.vk I.ni
    I.config.accumulator cd

/-- **One of the three events**, outside which the contract and the Rust verifier agree. -/
def Excluded : Prop :=
  S.LookupZeroDenominator H I cd ∨ S.EvalChallengeInDomain H I cd ∨ S.AccPairingCancels H I cd

variable {S H I cd}

/-- **In A2 the Rust verifier accepts.** So a contract that accepts in A2 accepts nothing that Rust
    rejects, and the security statement need not exclude A2. No hypothesis. -/
theorem rustAccepts_of_evalChallengeInDomain (h : S.EvalChallengeInDomain H I cd) :
    S.RustAccepts H I cd :=
  Reference.accepts_of_evalChallengeInDomain _ _ _ _ _ _ _ _ h

end Setting
end Midfall.Spec
