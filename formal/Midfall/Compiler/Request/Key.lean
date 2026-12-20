import Midfall.Compiler.Request.System

/-! Typed verifier keys, domains and the public-test-only request payload.
No domain coordinates, transcript representatives, degree values or
commitments are recomputed or defaulted. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances

namespace Codec

local infixr:60 " ×ᶜ " => pair

def domain : Codec (EvaluationDomain (Fr r)) :=
  (natural ×ᶜ natural ×ᶜ natural ×ᶜ scalar ×ᶜ scalar ×ᶜ
    scalar ×ᶜ scalar ×ᶜ scalar ×ᶜ scalar ×ᶜ natural ×ᶜ
    scalar ×ᶜ scalar ×ᶜ scalar.array ×ᶜ scalar).map
    (fun x => (x.n, x.k, x.extendedK, x.omega,
      x.omegaInv, x.extendedOmega, x.extendedOmegaInv, x.gCoset,
      x.gCosetInv, x.quotientPolyDegree, x.ifftDivisor, x.extendedIfftDivisor,
      x.tEvaluations, x.barycentricWeight))
    (fun (a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14) => ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩)
    (fun _ => rfl)

def permutationKey : Codec (Permutation.VerifyingKey G₁z) :=
  g1.array.map Permutation.VerifyingKey.commitments Permutation.VerifyingKey.mk (fun _ => rfl)

def key : Codec (VerifyingKey (Fr r) G₁z) :=
  (domain ×ᶜ g1.array ×ᶜ permutationKey ×ᶜ system ×ᶜ natural ×ᶜ scalar).map
    (fun x => (x.domain, x.fixedCommitments, x.permutation, x.cs,
      x.csDegree, x.transcriptRepr))
    (fun (a1,a2,a3,a4,a5,a6) => ⟨a1,a2,a3,a4,a5,a6⟩)
    (fun _ => rfl)

/-- Payload for disposable public test parameters only. The G2 scalar is
visible verbatim. Never pass private or ceremony material. -/
def payload : Codec Release.Pinned.Request :=
  (key ×ᶜ g1.list ×ᶜ publicExponent ×ᶜ natural ×ᶜ word.option).map
    (fun x => (x.key, x.basis, x.sG2, x.instances,
      x.tag))
    (fun (a1,a2,a3,a4,a5) => ⟨a1,a2,a3,a4,a5⟩)
    (fun _ => rfl)

end Codec

#assert_axioms Codec.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Codec.payload [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Request

