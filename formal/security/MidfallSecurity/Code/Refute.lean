import MidfallSecurity.Statements
import MidfallSecurity.Witness.CoreToy

/-!
# Code.Refute: T10 as restated by proposal C7 is false

## What this file is
A kernel-checked counterexample to `Statements.NoPanic` (T10) at `p = 7681` on the toy group of
layer I: a key that is the key of a circuit (`KeyOf`), an admissible environment (`EnvOk`), three
public inputs, and proof bytes on which `Reference.verify` panics at
`proofs/src/plonk/verifier.rs:605`, a site that is neither of the two the statement allows.

## What it is for
Finding F1 of chapter `docs/security/J-code.md` §3: `KeyOf` does not carry the planner's check
"advice queries" (`inside cs.adviceQueries cs.numAdviceColumns`, `Gen/Plan/Protocol.lean`), so
an advice query of a column that does not exist passes every field of `KeyOf`, and the query
collection of every proof that gets that far indexes the advice commitments out of range.

## Where it sits
Imports `Statements.lean` and layer I's `Witness/CoreToy.lean` (the gate-only toy key, its
circuit `gateCircuit` and `gate_keyOf`, whose proof this file follows field by field). Imported by
nothing: the main session decides whether the root imports it.

## The main declarations
* `csA`, `vkA`, `circA`: the toy gate key with one more advice query, of column 1
  (`numAdviceColumns = 1`); no expression reads it.
* `msgsA`: the honest messages of the toy with one more scalar, for the extra evaluation.
* `verify_panics`: `verify` on these bytes panics at `verifier.rs:605` (`decide +kernel`).
* `keyOfA`: `KeyOf circA Features.solidity tau 16 vkA`.
* `not_noPanic`: **`¬ Statements.NoPanic`** at `p = 7681`.

## How to read it
The recipe, in words: take any key the planner accepts and append to `cs.adviceQueries` a pair
`(column c, Rotation.cur)` with `c ≥ cs.numAdviceColumns`, leaving `numAdviceQueries` alone.
No field of `KeyOf` reads the advice-query list except through `QueriesConsistent` (which
constrains only the queries an expression names), `TraceKey.evals` (distinct names) and
`PointSetsFixed` (the grouping), and all three still hold. The proof must carry one more advice
evaluation; any scalar will do. The run reads every message, partially evaluates the identities,
builds the linearization query and then, in `collectQueries`, looks up advice commitment `c` of a
row that has `numAdviceColumns` entries: `Fault.panic "proofs/src/plonk/verifier.rs:605"`. The
Rust verifier at the pin indexes `advice_commitments[column.index()]` there and panics too.

## What it does not do
Nothing about keys that the planner accepts: those satisfy the check, and for them the chapter's
conditional theorem applies. The other two gaps of `J-code.md` §3 (F2: a permutation column with
no query in the current row; F3: a fixed query of a column with no commitment) are shown by
compiled runs only (scratch files recorded in the chapter), not here.

## Cost
About 30 s and 3.5 GB (two `decide +kernel` runs of the Reference: the verifier up to the panic,
and the key's decidable fields).

## Trust
No `sorry`, no axiom: `#print axioms not_noPanic` gives `propext`, `Classical.choice`,
`Quot.sound`.
-/

set_option autoImplicit false

namespace Midfall.Security.Code.Refute

open Midfall Midfall.Halo2 Midfall.Security Midfall.Security.Witness Polynomial

/-- The toy gate's constraint system with one more advice query, of column 1, which does not
    exist (`numAdviceColumns = 1`). `numAdviceQueries` is unchanged, so the blinding factors are
    too. -/
def csA : ConstraintSystem F :=
  { cs with adviceQueries :=
      cs.adviceQueries.push ({ index := 1, columnType := Any.adviceFirst }, .cur) }
/-- The toy gate key (`vkLit`, fixed commitment as a numeral) with that constraint system. -/
def vkA : VerifyingKey F G := { vkLit with cs := csA }
/-- The toy gate circuit with that constraint system: the same table, `ω`, `δ`, `σ`. -/
def circA : Circuit F := { gateCircuit with cs := csA }
/-- The toy's honest messages with one more scalar after the first advice evaluation (position
    4: one advice commitment, two quotient limbs, one advice evaluation). -/
def msgsA : List (Msg F G) := msgsLit.take 4 ++ [.fr 0] ++ msgsLit.drop 4

/-- Is the result the panic at site `s`? A Boolean test, for the kernel. -/
def isPanicAt (s : String) : Except Fault Unit → Bool
  | .error (.panic t) => t == s
  | _ => false

/-- `isPanicAt s` decides `= .error (.panic s)`. -/
theorem eq_of_isPanicAt {s : String} {r : Except Fault Unit} (h : isPanicAt s r = true) :
    r = .error (.panic s) := by
  unfold isPanicAt at h
  split at h
  · rename_i t; simp only [beq_iff_eq] at h; rw [h]
  · exact absurd h (by simp)

/-- **The Reference verifier panics at `verifier.rs:605` on the modified toy key.**
    In words: on the key `vkA`, the public inputs `[4, 9, 25]` and the bytes of `msgsA`, the
    byte-level Reference verifier stops with `Fault.panic "proofs/src/plonk/verifier.rs:605"`.
    **Hypotheses.** None.
    **Does not say** anything about other keys.
    **Proof.** The kernel evaluates the run (`decide +kernel` on `isPanicAt`). -/
theorem verify_panics :
    Reference.verify (Gₜ := G) env toyHash Features.solidity params vkA inst
      (Reference.msgsWire env msgsA) = .error (.panic "proofs/src/plonk/verifier.rs:605") :=
  eq_of_isPanicAt (by decide +kernel)


/-- **The modified key is the key of a circuit.** In words: `vkA` is the key of `circA` for the
    Solidity profile under the secret `tau`, with 16 powers: every field of `KeyOf`, including
    `KeyShape` (`TraceKey`, `PointSetsFixed`, the blinding bound) and `QueriesConsistent`.
    **Hypotheses.** None.
    **Does not say** that the planner accepts `vkA`: it does not ("advice queries").
    **Proof.** Field by field as `gate_keyOf` (`Witness/CoreToy.lean`): the decidable fields by
    the kernel, the fixed commitment by uniqueness of interpolation (`gate_fixedPoly`), the
    argument fields vacuously (no permutation, lookup or trash argument). -/
theorem keyOfA : KeyOf (G₂ := G) (Gₜ := G) circA Features.solidity tau 16 vkA where
  cs := rfl
  domain :=
    { rows := rfl
      logRows := rfl
      omega := rfl
      primitive := omega_primitive
      omegaInv := eq_inv_of_mul_eq_one_left (by decide +kernel)
      bary := eq_inv_of_mul_eq_one_left (by decide +kernel) }
  degree := eq_ok_of_okIs (by decide +kernel)
  fixed := by
    intro c hc
    have hc0 : c = 0 := by
      have : c < 1 := hc
      omega
    subst hc0
    have h : com tau qPoly = Multiplicative.ofAdd 5105 := by decide +kernel
    show some (Multiplicative.ofAdd 5105) = some (commit tau (gateCircuit.fixedPoly 0))
    rw [gate_fixedPoly, commit_toPoly, h]
  sigma := by
    intro j hj
    have h0 : circA.cs.permutation.columns.size = 0 := rfl
    omega
  fits := le_refl _
  shape :=
    { trace :=
        { plan := rfl
          committed := rfl
          columns := rfl
          rotations := by decide +kernel
          instances := by decide +kernel
          rows := rfl
          adviceSize := rfl
          challengeSize := rfl
          challenges := by decide +kernel
          degree := by decide
          chunks := by
            intro l hl
            have h0 : vkA.cs.lookups.toList = [] := rfl
            rw [h0] at hl
            exact absurd hl (List.not_mem_nil)
          selectors := by decide +kernel
          counts := by decide +kernel
          evals := by decide +kernel }
      pointSets := by decide +kernel
      blinding := ⟨6, eq_ok_of_okIs (by decide +kernel), by decide⟩ }
  selectors := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg Q hQ
      have h0 : circA.cs.gates = #[gate] := rfl
      rw [h0, Array.mem_singleton] at hg
      subst hg
      have h1 : gate.polys = #[.product qQ (.sum (.product aQ aQ) (.negated iQ))] := rfl
      rw [h1, Array.mem_singleton] at hQ
      subst hQ
      rfl
    · intro L hL
      have h0 : circA.cs.lookups = #[] := rfl
      rw [h0] at hL
      exact absurd hL (by simp)
    · intro T hT
      have h0 : circA.cs.trashcans = #[] := rfl
      rw [h0] at hT
      exact absurd hT (by simp)
  queries := by
    unfold QueriesConsistent
    decide +kernel
  boolean := by
    intro L hL
    have h0 : circA.cs.lookups = #[] := rfl
    rw [h0] at hL
    exact absurd hL (by simp)
  perm :=
    { bij := by
        have : circA.permCells = ∅ := by
          ext c
          simp only [Circuit.permCells, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h0 : circA.cs.permutation.columns.size = 0 := rfl
          omega
        rw [this]
        exact Set.bijOn_empty _
      delta_ne_zero := by decide +kernel
      cosets := by
        intro i _ hi
        have h0 : circA.cs.permutation.columns.size = 0 := rfl
        omega
      noSelector := by
        intro col hcol
        have h0 : circA.cs.permutation.columns = #[] := rfl
        rw [h0] at hcol
        exact absurd hcol (by simp) }
  char := by decide +kernel

/-- The toy environment is admissible (`gate_envOk`). -/
theorem envOk : EnvOk env Features.solidity := gate_envOk

/-- **T10 is false** (finding F1 of `J-code.md`).
    In words: at `p = 7681`, on the toy group, `Statements.NoPanic` fails: `vkA` is the key of
    `circA` (`keyOfA`), the environment is admissible (`envOk`), three public inputs are fewer
    than `2^31`, and the Reference verifier panics at `verifier.rs:605`, which is neither
    `logup.rs:460` nor `kzg/mod.rs:479`.
    **Hypotheses.** None.
    **Does not say** that T10 fails for keys the planner accepts; nor anything at BLS12-381,
    though the recipe does not depend on the field or the curve (only on the key's lists).
    **Proof.** Instantiate the statement at the witnesses and compare the strings. -/
theorem not_noPanic : ¬ Statements.NoPanic (p := 7681) (G₁ := G) (G₂ := G) (Gₜ := G) := by
  intro h
  have := h env toyHash Features.solidity params vkA circA tau 16 envOk keyOfA inst
    (Reference.msgsWire env msgsA) _ (by decide) verify_panics
  revert this
  decide

end Midfall.Security.Code.Refute
