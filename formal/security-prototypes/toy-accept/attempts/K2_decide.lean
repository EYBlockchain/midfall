import ToyAccept.GateLit
/-! Attempt K2: `decide` (the elaborator evaluates the instance, then the kernel checks). -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

set_option maxRecDepth 1000000 in
theorem toy_accepts_decide :
    isOk (verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit) = true := by
  decide
end Midfall.Security.ToyAccept
