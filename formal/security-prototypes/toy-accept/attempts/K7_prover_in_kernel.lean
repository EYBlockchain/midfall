import ToyAccept.GateLit
/-! Attempt K7: the prover inside the statement. The kernel runs the test prover and then the
    verifier: "the proof `proveGates` computes for this witness is accepted". -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

/-- Does the verifier accept what the prover computes? -/
def proverThenVerifier : Bool :=
  match proveGates setup inst #[aVals] with
  | .ok r => r.2 && isOk (verifyMsgs (Gₜ := G) env toyHash Features.solidity params vk inst r.1)
  | .error _ => false

#guard proverThenVerifier

theorem toy_prover_accepted : proverThenVerifier = true := by decide +kernel

#print axioms toy_prover_accepted
end Midfall.Security.ToyAccept
