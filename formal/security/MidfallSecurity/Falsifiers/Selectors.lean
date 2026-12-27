import MidfallSecurity.Piop.Vanishing.Gates

/-!
# Falsifiers.Selectors: `SelectorsLinear` cannot be dropped (SPEC §8 V3, §10.2)

## What this file is
Layer B's mis-verified gate `example` (`Piop/Vanishing/Gates.lean`) shows that, for the gate
`[s1 · a, s2 · a]` (both simple selectors), the identity the verifier checks for `s2 · a` is the
zero polynomial while the gate polynomial is `1`: it falsifies `gateIdentity_eq_denotePoly`
with `hlin` dropped. Here the same data are lifted to layer B's main gate lemma,
`gateIdentities_zeroOnRows_iff`, on a Core circuit: every hypothesis of that lemma holds
except `hlin`, the verifier's gate identities all vanish on the rows, and the gates do not hold
(`selectors_falsifier`).

## What it is for
SPEC §8 rule V3 (mandatory falsifier `SelectorsLinear`); chapter `docs/security/V3-falsifiers.md`.

## Where it sits
Imports layer B's `Gates.lean` (for `badCs`, `badGate`, `badEnv` and the lemma). Imported by
nothing; the main session adds it to the root module.

## How to read it
`selC` is a one-row Core circuit (`k = 0`, `ω = 1`) whose constraint system is layer B's `badCs`.

## What it does not do
No run of the verifier, no key (chapter §3). One row is enough for the lemma; a key needs more
(`KeyShape.blinding`).
-/

set_option autoImplicit false

namespace Midfall.Security.Falsifiers

open Midfall.Halo2 Polynomial
open Midfall.Security.Vanishing (badCs badGate badEnv gateIdentities gateIdentity ZeroOnRows
  GatesHold Interpolates)

section Selectors

/-- `17` is prime, so that `ZMod 17` is a field. -/
local instance fact_prime_seventeen_sel : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- **The circuit of the mis-verified gate**: layer B's `badCs` (one gate `[s1 · a, s2 · a]`,
    `s1` in fixed column 0, `s2` in fixed column 1, both simple), one row, `s1 = 0`, `s2 = 1`. -/
def selC : Circuit (ZMod 17) where
  cs := badCs
  k := 0
  ω := 1
  δ := 1
  fixed := fun c _ => if c = 0 then 0 else 1
  σ := id

/-- The table: the advice is `1`. -/
def selW : Assignment (ZMod 17) where
  advice _ _ := 1

/-- **Every hypothesis of `gateIdentities_zeroOnRows_iff` but `hlin` holds** for `badEnv` and
    `selC`: `ω = 1` is a primitive first root of unity, and `badEnv`'s constant polynomials
    interpolate the one row of the tables. Layer B's `SelectorsLinear badCs` fails: the gate's
    first simple selector is `s1`, and `s2 · a` is not linear in it.
    Proof: `IsPrimitiveRoot.one`; each column at row 0 by `simp`; `SelectorsLinear` at the second
    polynomial, `linearIn` decided. -/
theorem selectors_hypotheses :
    IsPrimitiveRoot badEnv.ω selC.n ∧ Interpolates badEnv (selC.tables #[] #[] selW) selC.n ∧
      ¬ Vanishing.SelectorsLinear badCs := by
  -- Strategy: as in the docstring.
  have hn : selC.n = 1 := rfl
  refine ⟨by rw [hn]; exact IsPrimitiveRoot.one, ⟨?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · intro c j hj
    rw [hn] at hj
    obtain rfl : j = 0 := by omega
    by_cases hc : c = 0 <;> simp [badEnv, selC, Circuit.tables, hc]
  · intro c j hj
    simp [badEnv, selC, Circuit.tables, selW]
  · intro c j hj
    simp [badEnv, selC, Circuit.tables, instCol]
  · intro i
    simp [badEnv, Circuit.tables]
  · have hfs : Midfall.Spec.firstSimple badGate = some ⟨0, true⟩ := rfl
    have h2 := h badGate (by simp [badCs]) (.product (.fixed (Vanishing.fq 1 1)) (.advice Vanishing.aq0))
      (by simp [badGate])
    rw [hfs] at h2
    exact absurd h2.1 (by decide)

/-- **Falsifier of `gateIdentities_zeroOnRows_iff` without `SelectorsLinear`.**
    * In words: with every hypothesis of layer B's main gate lemma but `hlin`
      (`selectors_hypotheses`), its left side holds (every identity the verifier checks
      vanishes on the rows: each is `s1 · …` and `s1 = 0`) and its right side fails (the gate
      polynomial `s2 · a` is `1` on row 0). So the verifier accepts the gates of a table that
      does not satisfy them, the finding of SPEC §10.2.
    * Hypotheses: none.
    * Does not say: that `Reference.verify` accepts a proof for `selW` (chapter §3).
    * Proof: `gateIdentity` of either polynomial is `fixed 0 · … = 0 · …`; the gate is read on
      row 0 by `Circuit.denote`. -/
theorem selectors_falsifier :
    (∀ P ∈ gateIdentities badEnv selC.cs, ZeroOnRows badEnv.ω selC.n P) ∧
      ¬ GatesHold selC #[] #[] selW := by
  -- Strategy: as in the docstring.
  have hfs : Midfall.Spec.firstSimple badGate = some ⟨0, true⟩ := rfl
  refine ⟨fun P hP i _ => ?_, fun h => ?_⟩
  · simp only [gateIdentities, selC, badCs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_map] at hP
    obtain ⟨Q, -, rfl⟩ := hP
    simp [gateIdentity, Vanishing.gateSelectorPoly, hfs, badEnv]
  · have h0 := h badGate (by simp [selC, badCs]) (.product (.fixed (Vanishing.fq 1 1)) (.advice Vanishing.aq0))
      (by simp [badGate]) 0 (by decide)
    simp [Circuit.denote, selC, selW, Vanishing.fq, Vanishing.aq0] at h0

end Selectors

end Midfall.Security.Falsifiers
