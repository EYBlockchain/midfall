/- Proto.Engine.Bridge: TRIMMED from Midfall/Yul/Bridge.lean. Only `Bridge.Dialect` (verbatim
   definition) and `externalCreate_none_ne` (verbatim proof) are kept; everything else in that
   2347-line file (determinism, observation, honest call relations, Keccak plumbing) is dropped,
   together with its imports of Midfall.Common.* and Midfall.Yul.{Externals,Contracts}. -/
import YulSemantics
set_option autoImplicit false

namespace Proto.Bridge
open YulSemantics YulSemantics.EVM

@[reducible] def Dialect (calls : ExternalCalls) (gas : ExternalGas) : YulSemantics.Dialect :=
  evmWithExternal calls ExternalCreates.none gas

theorem externalCreate_none_ne {kind : EVM.CreateKind} {value offset size : U256}
    {salt : Option U256} {st : EvmState} {r : BuiltinResult U256 EvmState}
    (h : externalCreate ExternalCreates.none kind value offset size salt st r) : False := by
  obtain ⟨resp, hcr, _⟩ := h
  exact absurd hcr (by simp [ExternalCreates.none])

end Proto.Bridge
