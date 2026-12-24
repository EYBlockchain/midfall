import ToyAccept.GateLit
/-! Attempt K8: `with_unfolding_all rfl` with no heartbeat limit (does the elaborator's
    definitional-equality check ever finish?). Run under a 240 s timeout. -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem toy_accepts_rfl_direct :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit = .ok () := by
  with_unfolding_all rfl
end Midfall.Security.ToyAccept
