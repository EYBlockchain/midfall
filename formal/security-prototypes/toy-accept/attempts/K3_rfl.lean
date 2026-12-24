import ToyAccept.GateLit
/-! Attempt K3: `rfl` as a term (elaborator defeq, then kernel). -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

set_option maxRecDepth 1000000 in
theorem toy_accepts_rfl :
    isOk (verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit) = true := rfl
end Midfall.Security.ToyAccept
