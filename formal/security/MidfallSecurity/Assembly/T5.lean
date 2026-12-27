import MidfallSecurity.Statements

/-!
# T5 assembled: deferred-check soundness of the accumulator

Layer F (assembly). The headline `Statements.DeferredCheckSound` (SPEC §7.5, restated by proposal
C5 on 2026-12-27) is layer H's `Accumulator.deferredCheckSound`, word for word. This file states
that, so that `#print axioms` on `t5` shows the headline's closure.

Main declaration: `t5`. Its closure has no `sorry` (checked: `propext`, `Classical.choice`,
`Quot.sound` only).
-/

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **T5 holds.** In words: for well-sized accumulators whose fixed-base names are all known, if
    not every one passes the pairing check, at most `batchErr F fc k` scalars make the fold pass.
    Proof: it is layer H's theorem; the two statements are the same proposition. -/
theorem t5 : Statements.DeferredCheckSound (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) :=
  Accumulator.deferredCheckSound

end Midfall.Security.Assembly
