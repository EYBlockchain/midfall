import Midfall.Reference.Verdict
import Midfall.Reference.Accepts
import Midfall.Reference.ZeroSafe
import Midfall.Proofs.ZeroSafe.Bridges

/-!
# The import path from the security package to the Reference verifier

The first module of the package `midfall-security` (`formal/security/lakefile.toml`). It proves one
thing only: that a module of this package can import the Reference verifier of the main package
(`formal/Midfall/Reference`) and name its entry point, with the main package's built files and
without building anything of it again.

## What it states

* `#check @Midfall.Reference.verify`: the entry point elaborates here with the type it has there.
* `#check @Midfall.Reference.ZeroSafe.Accepts` and
  `#check @Midfall.Proofs.ZeroSafe.zeroSafe_accepts_of_accepts`: the zero-safe verdict
  (`Midfall/Reference/ZeroSafe.lean`) and its bridge to `Accepts`
  (`Midfall/Proofs/ZeroSafe/Bridges.lean`) are in the closure too. These two imports bring 195
  more modules of the main package (232 in place of 37), so that the files of this package can
  state facts about either verdict without a first build of their own.
* `verify_accepts_of_accepts`: one fact about `verify`, read off the definition of `Accepts`: a
  call that `Accepts` holds for comes with a native proof that `verify` accepts. It is here to
  exercise the two imported modules together, not for its content.

## Trust

No `sorry` and no axiom of its own: `#print axioms` below lists what the fact depends on.
-/

set_option autoImplicit false

namespace Midfall.Security

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

#check @Midfall.Reference.verify
#check @Midfall.Reference.ZeroSafe.Accepts
#check @Midfall.Proofs.ZeroSafe.zeroSafe_accepts_of_accepts

/-- **A call that `Accepts` holds for has a native proof that `verify` accepts.**

    * Statement: if `Accepts E H F params vk ni acc cd`, then there are a native proof `π` and
      public inputs `inst` with `verify E H F params vk inst π = .ok ()`.
    * No hypothesis beyond the classes of the Reference.
    * Does not say: anything about `cd`, the count `ni` or the accumulator; those conjuncts of
      `Accepts` are dropped.
    * Proof: unfold `Accepts` and keep the second conjunct. -/
theorem verify_accepts_of_accepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes)
    (h : Accepts E H F params vk ni acc cd) :
    ∃ (π : Bytes) (inst : Array (Fr p)), verify (Gₜ := Gₜ) E H F params vk inst π = .ok () := by
  obtain ⟨π, inst, _, hv, _, _⟩ := h
  exact ⟨π, inst, hv⟩

#print axioms verify_accepts_of_accepts

end Midfall.Security
