import ToyAccept.GateLit
/-! Attempt K5: the control (a flipped evaluation) by `decide +kernel`. -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

theorem toy_rejects_bad_eval :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsBadEval =
      .error (.error .opening) :=
  openingError_of (by decide +kernel)
#print axioms toy_rejects_bad_eval
end Midfall.Security.ToyAccept
