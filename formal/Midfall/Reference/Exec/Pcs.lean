import Mathlib.Algebra.Field.ZMod
import Midfall.Reference.Common.Curve
import Midfall.Reference.Common.Codec
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Features
import Midfall.Reference.Exec.Query
import Midfall.Reference.Exec.Transcript
import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Midfall.Reference.Exec.Pcs: the polynomial-commitment-scheme interface, at KZG

## Purpose
Ports the verifier half of Rust's `PolynomialCommitmentScheme` and `Guard` traits as records of
functions (port convention R9). Reference layer: the Rust verifier as Lean functions
(docs/SPEC.md §2.3, §3). The record exists although KZG is the only instantiation because the
Rust verifier calls the multi-open through the trait (`CS::multi_prepare`,
`proofs/src/plonk/verifier.rs:651`, generic in `CS`), so `Exec/Verifier.lean` is written against
the record and `Pcs.kzg` is the point where `CS := KZGCommitmentScheme<E>`. The trait `MSM`, by
contrast, is not a record (see `Exec/Kzg/Msm.lean`). Imported by `Exec/Verifier.lean` and
`Exec/Native.lean`; `Spec/Exclusions.lean` uses `Pcs` and `Pcs.kzg`.

## Main definitions
* `Guard`: the guard's `verify` method, a function from the guard value and the verifier
  parameters to success or a fault (`proofs/src/poly/commitment.rs:77-80`).
* `Guard.batchVerify`: the default `batch_verify` method, with its length assertion as a panic
  site and the first error returned (`commitment.rs:82-93`).
* `Pcs`: the verifier-reachable projection of `PolynomialCommitmentScheme`, its one field being
  `multi_prepare` (`commitment.rs:16-74`, the method at `:65-73`).
* `Pcs.kzg`: the KZG instantiation, `multiPrepare` of `Exec/Kzg/MultiOpen.lean`
  (`proofs/src/poly/kzg/mod.rs:321-574`).
* `Pcs.kzgGuard`: the KZG guard, `DualMSM.verify` against `ParamsVerifierKZG`
  (`proofs/src/poly/kzg/msm.rs:223-234`).

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. Of the trait's methods only `multi_prepare` is reached by the verifier; the prover-side
methods and the trait `Params` are recorded as not ported at the end of the file.

## References
docs/SPEC.md §2.3, §3. Rust: `proofs/src/poly/commitment.rs` (whole file),
`proofs/src/poly/kzg/mod.rs:321-574`, `proofs/src/poly/kzg/msm.rs:223-234`,
`proofs/src/plonk/verifier.rs:651`. Port conventions R1 to R10: module docstring of
`Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- rust: proofs/src/poly/commitment.rs:77-80 (trait Guard, the verify method).
    The guard is the value multi_prepare returns - a DualMSM - and params are
    the verifier parameters, so the record is a function between them. The
    Rust returns Result<(), poly::Error>; the port returns Except Fault, with
    no separate type for poly::Error. Instantiated at DualMSM.verify
    (Exec/Kzg/Msm.lean). -/
structure Guard (G P : Type) where
  verify : G → P → Except Fault Unit

/-- rust: proofs/src/poly/commitment.rs:82-93 (Guard::batch_verify, the default
    method). It asserts the two iterators agree in length (:88, a panic site),
    zips - which truncates, though the assert makes that unreachable - and
    short-circuits on the first error via try_for_each. The port keeps all of
    that: foldlM over the zip stops at the first error exactly like
    try_for_each. -/
def Guard.batchVerify {G P : Type} (g : Guard G P) (guards : Array G)
    (params : Array P) : Except Fault Unit := do
  unless guards.size == params.size do
    throw (Fault.panic "proofs/src/poly/commitment.rs:88")
  ((List.zip guards.toList params.toList).foldlM
    (init := ()) fun _ (guard, p) => g.verify guard p)

/-- rust: proofs/src/poly/commitment.rs:16-74 (trait
    PolynomialCommitmentScheme), the verifier-reachable projection. The
    associated types collapse to concrete ones under the KZG instantiation:
    Commitment = E::G1, VerifierParameters = ParamsVerifierKZG,
    VerificationGuard = DualMSM. -/
structure Pcs (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ] where
  /-- rust: commitment.rs:65-73 (multi_prepare), implemented for KZG at
      poly/kzg/mod.rs:321-574 and ported as Midfall.Halo2.multiPrepare
      (Exec/Kzg/MultiOpen.lean). -/
  multiPrepare : Array (VerifierQuery (Fr p) G₁) →
                 TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ)

/-- The KZG instantiation of the record (rule R9). The four arguments are the
    configuration the Rust reads off the type and the environment: the point
    codec, the field constants, the cargo features (R8) and `dummyQueries`,
    whether the multi-open adds dummy queries (`VerifierEnv.dummyQueries`:
    midnight-proofs `fewer-point-sets` compiled in and its run-time switch on,
    poly/kzg/mod.rs:331-334). -/
def Pcs.kzg {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) : Pcs p G₁ G₂ Gₜ where
  multiPrepare := fun queries =>
    Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat
      dummyQueries queries

/-- The Guard record at the KZG instantiation: DualMSM against
    ParamsVerifierKZG. rust: poly/kzg/msm.rs:223-234 (impl Guard for DualMSM). -/
def Pcs.kzgGuard {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ] :
    Guard (DualMSM (Fr p) G₁ G₂ Gₜ) (ParamsVerifierKZG G₁ G₂) where
  verify := fun g params => DualMSM.verify g params

/-! rust: proofs/src/poly/commitment.rs:18-19 (type Parameters), :38 (gen_params),
    :44 (commit), :48-51 (commit_lagrange), :54-61 (multi_open): not
    verifier-reachable. All five are the prover half of the trait, and the
    port covers the verifier only. Evidence: gen_params and the two
    commit methods are called from plonk/keygen.rs and plonk/prover.rs;
    multi_open from plonk/prover.rs only. get_verifier_params (:41) is, for KZG,
    a call of ParamsKZG::verifier_params (poly/kzg/mod.rs:153-155,
    poly/kzg/params.rs:313-321), which the port has as ParamsVerifierKZG.ofParams. -/

/-! rust: proofs/src/poly/commitment.rs:96-129 (trait Params: max_k,
    g_monomial_size, downsize, downsize_from_circuit): not verifier-reachable.
    The trait is implemented by ParamsKZG (the prover SRS), not by
    ParamsVerifierKZG, which has no Params impl (poly/kzg/params.rs:280-307).
    max_k is used by keygen to validate the SRS, a path the port does not
    cover: the VK is imported from Rust. -/

end Midfall.Halo2
