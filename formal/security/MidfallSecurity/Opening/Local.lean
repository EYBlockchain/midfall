import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Kzg.Params
import Midfall.Reference.Exec.Kzg.GSMul
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Features
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Opening.Local: stand-ins for Core definitions (TO BE REPLACED by `Core/Key`, `Core/Batch`, `Core/Sampler`)

* What this file is: local copies of the SPEC §5 definitions layer E needs, written while
  `Core/Key.lean`, `Core/Batch.lean`, `Core/Sampler.lean` did not exist.
* What it is for: `commit`, `SrsOf`, `weight`, `batchWeights`, `batchErr`, `fibreMax`.
* Where it sits: imports the Reference's `Msm`, `Params`, `GSMul`, `Arith`; used by every
  file of `Opening/`.
* How to read it: each definition says which Core definition replaces it.
* What it does not do: prove anything about `batchErr` (that is Core/Batch).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- STAND-IN for `Core/Key.commit`: `commit τ f = [f(τ)]₁`. -/
def commit (τ : Fr p) (f : (Fr p)[X]) : G₁ := gsmul (f.eval τ) P.g₁

/-- STAND-IN for `Core/Key.SrsOf`: the verifier parameters are those of the secret `τ`. -/
def SrsOf (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) : Prop :=
  params = ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)

/-- STAND-IN: the `j`-th batching weight of challenge `c`: `c ^ j`, cut to 128 bits when the
    feature is on (`truncatedPowers`, `Arith.lean:342`). -/
def weight (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (j : ℕ) : Fr p :=
  if F.truncatedChallenges then truncate fc.numBits (c ^ j) else c ^ j

/-- STAND-IN for `Core/Batch.batchWeights`, from the Reference's own `powers`/`truncatedPowers`. -/
def batchWeights (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) : Array (Fr p) :=
  (if F.truncatedChallenges then truncatedPowers fc.numBits c n else powers c n).toArray

/-- STAND-IN for `Core/Batch.batchErr` (SPEC §5.3): the largest number of challenges that send
    one non-zero vector of `n` errors to zero under the verifier's weights. A defined number. -/
noncomputable def batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ) : ℕ :=
  ⨆ e : {e : Fin n → Fr p // e ≠ 0},
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e.1 j = 0}

/-- STAND-IN for `Core/Sampler`: the largest fibre of a map on a finite type (for `truncate`
    it is `⌈p / 2^128⌉` for BLS12-381; for the identity it is `1`). A defined number. -/
noncomputable def fibreMax {α β : Type} (f : α → β) : ℕ := ⨆ b : β, Set.ncard (f ⁻¹' {b})

/-- The `x3` the verifier uses, from the raw squeezed value (`MultiOpen.lean:342`). -/
def x3Of (F : Features) (fc : FieldConsts (Fr p)) (x3raw : Fr p) : Fr p :=
  if F.truncatedChallenges then truncate fc.numBits x3raw else x3raw

/-- The weights read through `batchWeights` are `weight` (the stream is a prefix-stable list). -/
theorem batchWeights_getD (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) {n j : ℕ}
    (hj : j < n) : (batchWeights F fc c n).getD j 0 = weight F fc c j := by
  -- Strategy: induction on `n` through `powers.go`; `truncatedPowers` is `map truncate`.
  sorry

end Midfall.Security.Opening
