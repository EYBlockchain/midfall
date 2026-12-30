import MidfallSecurity.Witness.CoreToy
import MidfallSecurity.Witness.FullCore
import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Piop.Logup.Sound

/-!
# Kernel-checked obstructions for C29--C31

Small examples showing which hypotheses really are absent from `KeyOf` and from the guarded bad
sets.  They use kernel reduction (`decide +kernel`), never `native_decide`, and no new axioms.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Security Midfall.Security.Logup
open Midfall.Security.Witness

/-! ## C29: `KeyOf` permits unused extra fixed commitments -/

/-- The gate-only toy key with one additional fixed commitment.  After C29 this key is no longer
    a `KeyOf` key: its fixed-commitment array has two entries for one fixed column. -/
def vkExtraFixed : VerifyingKey F G :=
  { vk with fixedCommitments := #[com tau qPoly, 1] }

theorem not_keyOf_extraFixed :
    ¬ KeyOf (G₂ := G) (Gₜ := G) gateCircuit Features.solidity tau 16 vkExtraFixed := by
  intro h
  have hs := h.fixedSize
  have hsz : vkExtraFixed.fixedCommitments.size = 2 := by decide +kernel
  have hcol : gateCircuit.cs.numFixedColumns = 1 := rfl
  omega

/-! ## C30: a large `minimumDegree` under a single outer quotient commitment -/

/-- Solidity features except that the outer verifier uses one quotient commitment. -/
def outerSingleFeatures : Features :=
  { Features.solidity with outerSingleHCommitment := true }

/-- The gate-only circuit with an explicitly large minimum degree. -/
def highMinCircuit : Circuit F :=
  { gateCircuit with cs := { gateCircuit.cs with minimumDegree := some 100 } }

/-- The old residual bound has no factor which can absorb this `circDeg`. -/
theorem c30_degree_bound_fails :
    outerSingleFeatures.outerSingleHCommitment = true ∧
    circDeg highMinCircuit = 100 ∧
    ¬ circDeg highMinCircuit ≤
      (maxExprDegC highMinCircuit + 2) *
        (quotientLimbsC highMinCircuit outerSingleFeatures + 1) := by
  decide +kernel

/-! ## C31: different-width tuples can make `badTheta` the whole field -/

local instance fact_prime_7681 : Fact (Nat.Prime 7681) := ⟨by norm_num⟩

/-- One selected row.  Its input `[0,1]` is not the table tuple `[1]`, but both compress to `1`
    for every challenge. -/
def nonUniformRows : Rows (ZMod 7681) Unit where
  sel := fun _ => 1
  input := fun _ _ => [0, 1]
  table := fun _ => [1]

theorem nonUniformRows_not_widthUniform :
    ¬ WidthUniform 1 1 nonUniformRows := by
  intro h
  have hw := h.1 0 (by omega) ()
  norm_num [nonUniformRows] at hw

/-- Thus the unguarded compressed-relation bad set is all of `ZMod 7681`; discarding it when
    `WidthUniform` fails loses exactly the challenges needed by the soundness branch. -/
theorem badTheta_nonUniformRows_eq_univ :
    badTheta 1 nonUniformRows = Set.univ := by
  apply Set.eq_univ_of_forall
  intro θ
  constructor
  · intro hsat
    obtain ⟨i', hi', heq⟩ := hsat 0 (by omega) (by simp [nonUniformRows]) ()
    norm_num [nonUniformRows] at heq
  · intro i hi hsel j
    refine ⟨0, by omega, ?_⟩
    simp [nonUniformRows, compress]

end Midfall.Security.Assembly
