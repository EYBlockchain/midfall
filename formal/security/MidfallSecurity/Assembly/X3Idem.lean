import MidfallSecurity.Opening.Local
import MidfallSecurity.Opening.Rounds
import MidfallSecurity.Core.Sampler

/-!
# Idempotence of the `x3` cut

`x3Of F fc x = truncate fc.numBits x` when truncation is on, and `x` otherwise.  The cut is
idempotent (`truncate_truncate`, `x3Of_x3Of`), so a raw `x3` in the opening bad set gives its cut
`x3Of x` in the same bad set (`mem_bad3_x3Of`).  This is used when the opening bad-set
membership of the raw squeezed challenge is lifted to the challenge-list entry, which stores the
cut value.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Polynomial Midfall.Security Midfall.Security.Opening Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The reference byte cut is idempotent. -/
theorem truncate_truncate (numBits : ℕ) (x : Fr p) :
    truncate numBits (truncate numBits x) = truncate numBits x := by
  set m : ℕ := 256 ^ min (divCeil (divCeil numBits 8) 2) 32 with hm
  have h1 : truncate numBits x = ((x.val % m : ℕ) : Fr p) := truncate_eq_mod numBits x
  rw [h1, truncate_eq_mod, ZMod.val_natCast]
  set n : ℕ := x.val % m with hn
  have hleft : ((n % p) % m : ℕ) = (n % p) % m := rfl
  rw [hleft]
  by_cases hmp : m ≤ p
  · have hnp : n % p = n := Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hmp)
    have hnm : n % m = n := Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))
    rw [hnp, hnm]
  · have hpm : p < m := Nat.lt_of_not_ge hmp
    have hlt : n % p < m := lt_trans (Nat.mod_lt _ (Fact.out : Nat.Prime p).pos) hpm
    rw [Nat.mod_eq_of_lt hlt]
    exact (ZMod.natCast_eq_natCast_iff' (n % p) n p).mpr (Nat.mod_mod _ _)

/-- The `x3` cut of the opening is idempotent. -/
theorem x3Of_x3Of (F : Features) (fc : FieldConsts (Fr p)) (x : Fr p) :
    x3Of F fc (x3Of F fc x) = x3Of F fc x := by
  unfold x3Of
  by_cases h : F.truncatedChallenges
  · simp [h, truncate_truncate]
  · simp [h]

/-- A raw `x3` in the opening `bad3` set gives its cut in the same bad set. -/
theorem mem_bad3_x3Of (Γ : Grouped p) (F : Features) (fc : FieldConsts (Fr p))
    (w1 : ℕ → Fr p) (x2 x3raw : Fr p) (f : Polynomial (Fr p))
    (h : x3raw ∈ Γ.bad3 F fc w1 x2 f) :
    x3Of F fc x3raw ∈ Γ.bad3 F fc w1 x2 f := by
  simp only [Grouped.bad3, Set.mem_ofPred_eq] at h ⊢
  rw [x3Of_x3Of]
  exact h

end Midfall.Security.Assembly
