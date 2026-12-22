import Midfall.Reference.Common.Curve

/-!
# Midfall.Reference.Exec.Kzg.Params: the KZG verifier parameters

## Purpose
Ports `ParamsVerifierKZG`, the three G2 points the final pairing check of the Rust verifier
uses, with its two Rust constructors. Layer: Reference, the Rust verifier written as Lean
functions (docs/SPEC.md §2.3, §3). `Exec/Kzg/Msm.lean` (the pairing check `DualMSM.check`),
`Exec/Verifier.lean`, `Exec/Accumulator.lean` and `Midfall/Spec/Input.lean` use it.

## Main definitions
* `ParamsVerifierKZG`: `s_g2` and the two prepared points `n_g2_prepared`, `s_g2_prepared`
  (`proofs/src/poly/kzg/params.rs:280-284`), stored as points.
* `ParamsVerifierKZG.ofParams`: `ParamsKZG::verifier_params` (`params.rs:313-321`), which
  negates the parameters' own `g2`.
* `ParamsVerifierKZG.read`: `ParamsVerifierKZG::read` (`params.rs:296-307`), which negates the
  canonical G2 generator.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
The structure literal leaves the three points unrelated; the pairing check is Rust's only when
the parameters are built by `ofParams` from the SRS (docs/port-audit.md F4). A `G2Prepared` is
a precomputation from a point with no further content, so the port stores the point.

## References
docs/SPEC.md §2.3 ("Values the reference takes as parameters"). Rust:
`proofs/src/poly/kzg/params.rs:280-321`. docs/port-audit.md F4, F12l.
-/

namespace Midfall.Halo2

/-- rust: proofs/src/poly/kzg/params.rs:280-284
    ParamsVerifierKZG { s_g2, n_g2_prepared, s_g2_prepared }.

    G2Prepared is a straight-line program precomputed from a point: it adds no
    mathematical content, so the port stores the points and keeps the field
    names. G₁ is a phantom parameter: the Rust type is ParamsVerifierKZG<E>,
    generic in the pairing engine, and the port's signatures name both groups,
    but the struct has no G1 field (unlike ParamsKZG). -/
structure ParamsVerifierKZG (G₁ G₂ : Type) where
  /-- rust: s_g2 -/
  sG2 : G₂
  /-- rust: n_g2_prepared -/
  nG2Prepared : G₂
  /-- rust: s_g2_prepared -/
  sG2Prepared : G₂

/-- rust: proofs/src/poly/kzg/params.rs:313-321
    ParamsKZG::verifier_params. The prover side is out of scope, but this
    constructor is what pins the relationship the pairing check relies on:
    n_g2 is the negation of the *loaded* g2 (docs/port-audit.md F4). -/
def ParamsVerifierKZG.ofParams {G₁ G₂ : Type} [Group G₂] (g2 sG2 : G₂) :
    ParamsVerifierKZG G₁ G₂ :=
  { sG2, nG2Prepared := g2⁻¹, sG2Prepared := sG2 }

/-- rust: proofs/src/poly/kzg/params.rs:296-307 ParamsVerifierKZG::read.

    A hazard: read builds n_g2_prepared from -G2Affine::generator() while
    verifier_params builds it from -self.g2. The two agree only when the
    params file's g2 is the canonical generator. A params file with g2 = c*G2
    (c != 1) therefore behaves differently depending on how the verifier
    parameters were obtained, and the DualMSM check would enforce a different
    equation. The port keeps both constructors so the difference stays
    visible; the Rust test the reference models uses verifier_params
    (docs/port-audit.md F4). -/
def ParamsVerifierKZG.read {G₁ G₂ : Type} [Group G₂] (g2Gen sG2 : G₂) :
    ParamsVerifierKZG G₁ G₂ :=
  { sG2, nG2Prepared := g2Gen⁻¹, sG2Prepared := sG2 }

end Midfall.Halo2
