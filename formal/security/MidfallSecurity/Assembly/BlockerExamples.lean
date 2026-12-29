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

/-- The gate-only toy key with one additional fixed commitment.  The circuit still has one fixed
    column; the extra entry is not constrained by `KeyOf.fixed`. -/
def vkExtraFixed : VerifyingKey F G :=
  { vk with fixedCommitments := #[com tau qPoly, 1] }

/-- Appending that entry preserves every field of `KeyOf`. -/
theorem gate_keyOf_extraFixed :
    KeyOf (G₂ := G) (Gₜ := G) gateCircuit Features.solidity tau 16 vkExtraFixed where
  cs := gate_keyOf.cs
  domain := gate_keyOf.domain
  degree := gate_keyOf.degree
  fixed := by
    intro c hc
    have hc0 : c = 0 := by
      have : c < 1 := hc
      omega
    subst c
    exact gate_keyOf.fixed 0 hc
  sigma := gate_keyOf.sigma
  fits := gate_keyOf.fits
  shape := key_shape_of_key_eq (feat := Features.solidity) (vk := vk) (vk' := vkExtraFixed)
    rfl rfl rfl rfl gate_keyOf.shape
  selectors := gate_keyOf.selectors
  queries := gate_keyOf.queries
  boolean := gate_keyOf.boolean
  perm := gate_keyOf.perm
  char := gate_keyOf.char

/-- Consequently the upper bound used throughout the opening assembly cannot be derived from
    `KeyOf`: the example has two fixed commitments but only one fixed column. -/
theorem not_hfixSize_extraFixed :
    ¬ vkExtraFixed.fixedCommitments.size ≤ gateCircuit.cs.numFixedColumns := by
  decide +kernel

/-- Packaged C29 obstruction. -/
theorem c29_keyOf_does_not_imply_hfixSize :
    ∃ vk' : VerifyingKey F G,
      KeyOf (G₂ := G) (Gₜ := G) gateCircuit Features.solidity tau 16 vk' ∧
      ¬ vk'.fixedCommitments.size ≤ gateCircuit.cs.numFixedColumns :=
  ⟨vkExtraFixed, gate_keyOf_extraFixed, not_hfixSize_extraFixed⟩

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
