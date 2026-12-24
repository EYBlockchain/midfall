import ToyAccept.GateLit
/-! Attempt K1: the whole message-level run by `decide +kernel`. -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

theorem toy_accepts :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit = .ok () :=
  ok_of_isOk (by decide +kernel)

#print axioms toy_accepts
end Midfall.Security.ToyAccept
