import ToyAccept.GateLit
/-! Attempt K4: `rfl` on the statement itself, no Bool test. -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

set_option maxRecDepth 1000000 in
theorem toy_accepts_rfl_direct :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit = .ok () := by
  with_unfolding_all rfl
end Midfall.Security.ToyAccept
