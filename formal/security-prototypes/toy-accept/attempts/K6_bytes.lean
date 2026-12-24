import ToyAccept.GateLit
/-! Attempt K6: the byte-level verdict `Reference.verify` on the proof bytes, by `decide +kernel`.
    The proof bytes are the wire form of the literal messages (328 bytes). -/
namespace Midfall.Security.ToyAccept
open Midfall Midfall.Halo2

/-- The native proof: five points of 48 bytes and three scalars of 32 bytes. -/
def proofBytes : Bytes := wire env msgsLit

#guard proofBytes.size == 336
#guard isOk (Reference.verify (Gₜ := G) env toyHash Features.solidity params vkLit inst proofBytes)

theorem toy_verify_accepts :
    Reference.verify (Gₜ := G) env toyHash Features.solidity params vkLit inst proofBytes
      = .ok () :=
  ok_of_isOk (by decide +kernel)

#print axioms toy_verify_accepts
end Midfall.Security.ToyAccept
