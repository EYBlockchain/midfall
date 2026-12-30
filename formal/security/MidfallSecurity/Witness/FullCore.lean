import MidfallSecurity.Witness.CoreToy
import MidfallSecurity.Witness.FullAccept
import MidfallSecurity.Witness.ForgeAccept
import MidfallSecurity.Assembly.Layers
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# Witness.FullCore: Core's hypotheses hold on the joint key, and T8

## Purpose
Layer I (non-vacuity), task W3.3 for the circuits of `Full.lean` and theorem T8
(`Statements.JointWitness`, restated by proposal C9: the circuit must have a permutation column,
a lookup and a trash argument). `CoreToy.lean` did W3.3 for the gate-only key, which has none of
the three; here the same hypotheses (`EnvOk`, `DeltaOf`, `SrsOf`, `KeyOf`, `inst.size ≤ n`) are
shown on the joint key `(setupOf true true true).vk`, whose honest proof the kernel accepts
(`FullAccept.lean`). So the hypotheses about the arguments (`PermutationOk`,
`LookupSelectorsBoolean`, the lookup and trash parts of `SelectorsLinear`, the characteristic
bound, the sigma commitments) are met together with acceptance (SPEC §8 V1, V2).

## Main definitions
* `swapCells`: the permutation of cells that exchanges `(a, 1)` and `(b, 0)`.
* `fixedValsOf`, `circuitOf`: the circuit of `csWith perm lookup trash` as a Core `Circuit`
  (`k = 4`, `ω = 7098`, `δ = 17^512`, fixed columns `q`, `T`, `qt`, `σ = swapCells` when the
  permutation argument is on).
* `fullCircuit`: `circuitOf true true true`, the joint circuit.
* `fullAssignment`: the witness of `Full.lean` (advice columns `a`, `b`) as a Core assignment.

## Main statements
* `full_keyOf`: `(setupOf true true true).vk` is the key of `fullCircuit` for the Solidity
  profile under `tau`, with 16 powers; every field of `KeyOf`, none vacuous.
* `full_deltaOf`: the environment's `δ` is the circuit's.
* `full_verify_accepts`: the byte-level `Reference.verify` accepts the wire bytes of `fullLit`.
* `full_satisfied`: the witness satisfies `fullCircuit` for the public inputs `[4, 9, 25]`
  (gates, the copy constraint, the lookup and the trash argument).
* `fullCircuit_challengeFree`: the joint circuit reads no challenge.
* `full_no_satisfied_false`: the false public inputs `instFalse = [4, 9, 17]` have no satisfying
  assignment (gate row 2 from `not_square_17_core`).
* `vkAt`, `full_keyOfAt`, `full_keyOf_all`: the joint key as a family over every `τ`.
* `full_forge_verify_accepts`: the byte-level verifier accepts `forgedLit` for `instFalse`.
* `full_knownSecretForgery`: **T8's forgery** at `Layers.ofLayers` for every `pend`.
* `jointWitness`: **T8**, `Statements.JointWitness` at `p = 7681` on the toy group.

## Proof strategy
As `CoreToy.lean`: everything is a computation on literals decided by the kernel
(`decide +kernel` on small closed propositions), except
1. the fixed and sigma commitments: Core commits to Lagrange interpolants (noncomputable), the
   key to the fixture's coefficient lists; uniqueness of interpolation (`interpolate_eq_toPoly`)
   identifies them once the kernel has checked the sixteen values of each list;
2. the bijection of the permutation: `swapCells` is an involution that maps the usable cells to
   themselves (`Set.InvOn.bijOn`);
3. acceptance of the bytes: from the message-level verdict `full_accepts_lit` through the main
   package's wire lemmas (`verify_iff_msgs`, `schedWire_schedule`), with the kernel checking only
   that the message kinds of `fullLit` are the key's schedule. No second run of the verifier.

## Assumptions
None. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## References
SECURITY-SPEC §5.5 to §5.7, §8 V1 and V2; `docs/security/statement-changes.md` §C9; chapter
`docs/security/I-nonvacuity.md` §6 item 2; `CoreToy.lean` (the gate-only key, same method).
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2 Polynomial

/-! ## The circuits of `Full.lean` as Core circuits -/

/-- The permutation of the cells of the copy constraint `(a, 1) = (b, 0)`: those two cells are
    exchanged, every other cell is fixed. Cells are `(permutation column, row)`; `a` is
    permutation column 0, `b` column 1. -/
def swapCells (c : ℕ × ℕ) : ℕ × ℕ :=
  if c = (0, 1) then (1, 0) else if c = (1, 0) then (0, 1) else c

/-- The fixed columns of `csWith perm lookup trash` as value lists on the sixteen rows: the gate
    switch `q` (1 on the usable rows), the table `T`, the trash selector `qt`. -/
def fixedValsOf (perm lookup trash : Bool) : List (List F) :=
  [qValsOf (csWith perm lookup trash), tVals, qtVals]

/-- The circuit of `Full.lean` for a choice of arguments, as a Core circuit: its constraint
    system `csWith perm lookup trash`, `n = 2 ^ 4`, the domain's generator, the environment's
    `δ`, the fixed columns of `fixedValsOf`, and `σ = swapCells` when the permutation argument is
    on (the identity otherwise). -/
def circuitOf (perm lookup trash : Bool) : Circuit F :=
  { cs := csWith perm lookup trash, k := 4, ω := dom.omega, δ := delta,
    fixed := fun c i => ((fixedValsOf perm lookup trash).getD c []).getD i 0,
    σ := if perm then swapCells else id }

/-- The joint circuit: the gate, the copy constraint, the lookup and the trash argument. -/
def fullCircuit : Circuit F := circuitOf true true true

/-- The witness of the joint run: advice column 0 is `a` (`aOf 7`, the square roots `2, 3, 5`,
    then zeros on the usable rows), column 1 is `b` (`bFull`); every other column is zero. -/
def fullAssignment : Assignment F :=
  ⟨fun c i => if c = 0 then (aOf 7).getD i 0 else if c = 1 then bFull.getD i 0 else 0⟩

/-- The joint key. -/
abbrev vkFull : VerifyingKey F G := (setupOf true true true).vk

/-- The joint key family: the same key shape and polynomials as `vkFull`, with the fixed and
    sigma commitments taken under the setup secret `τ` (written as explicit arrays so the sizes
    are definitionally those of `vkFull`). -/
def vkAt (τ : F) : VerifyingKey F G :=
  { domain := dom,
    fixedCommitments :=
      #[com τ (Poly.interp dom.omegaInv dom.n (qValsOf (csWith true true true))),
        com τ (Poly.interp dom.omegaInv dom.n tVals),
        com τ (Poly.interp dom.omegaInv dom.n qtVals)],
    permutation :=
      ⟨#[com τ (Poly.interp dom.omegaInv dom.n (sigmaVals.getD 0 [])),
        com τ (Poly.interp dom.omegaInv dom.n (sigmaVals.getD 1 []))]⟩,
    cs := csWith true true true,
    csDegree := 3,
    transcriptRepr := 4242 }

/-- The lookup of the joint circuit, `a ∈ T` with the constant selector 1. -/
def lookupAT : LogupBatchedArgument F :=
  { name := "a in T", selector := .constant 1, inputExpressions := #[#[aQ]],
    tableExpressions := #[tQ] }

/-- The trash argument of the joint circuit, `b · (b - 3) = 0` where `qt = 1`. -/
def trashB : TrashArgument F :=
  { name := "b in {0,3}", selector := qtQ,
    constraintExpressions := #[.product bQ (.sum bQ (.constant (-3)))] }

/-- The arrays of the joint constraint system, as literals. -/
theorem fullCircuit_arrays :
    fullCircuit.cs.gates = #[gate] ∧ fullCircuit.cs.lookups = #[lookupAT] ∧
    fullCircuit.cs.trashcans = #[trashB] ∧
    fullCircuit.cs.permutation.columns = #[advCol 0, advCol 1] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The joint circuit has seven usable rows: its blinding factor is 8 (the gate-only key's is
    6), so `16 - (8 + 1) = 7`. -/
theorem fullCircuit_usable : fullCircuit.usable = 7 := by decide +kernel

/-- **The joint circuit is challenge-free.** None of its gate, lookup or trash expressions
    reads a challenge. -/
theorem fullCircuit_challengeFree : fullCircuit.ChallengeFree := by
  -- each array is a literal; every expression node of the query is fixed, advice, instance or
  -- constant, so `Expression.noChallenge` is `true`
  obtain ⟨hg, hl, ht, -⟩ := fullCircuit_arrays
  refine ⟨?_, ?_, ?_⟩
  · intro g hg' P hP
    rw [hg, Array.mem_singleton] at hg'
    subst hg'
    have h1 : gate.polys = #[.product qQ (.sum (.product aQ aQ) (.negated iQ))] := rfl
    rw [h1, Array.mem_singleton] at hP
    subst hP
    rfl
  · intro L hL
    rw [hl, Array.mem_singleton] at hL
    subst hL
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hins e he
      have h1 : lookupAT.inputExpressions = #[#[aQ]] := rfl
      rw [h1, Array.mem_singleton] at hins
      subst hins
      rw [Array.mem_singleton] at he
      subst he
      rfl
    · intro e he
      have h1 : lookupAT.tableExpressions = #[tQ] := rfl
      rw [h1, Array.mem_singleton] at he
      subst he
      rfl
  · intro T hT
    rw [ht, Array.mem_singleton] at hT
    subst hT
    refine ⟨rfl, ?_⟩
    intro e he
    have h1 : trashB.constraintExpressions = #[.product bQ (.sum bQ (.constant (-3)))] := rfl
    rw [h1, Array.mem_singleton] at he
    subst he
    rfl

/-- `swapCells` undoes itself. -/
theorem swapCells_swapCells (c : ℕ × ℕ) : swapCells (swapCells c) = c := by
  -- three cases: the two exchanged cells, and the fixed ones
  unfold swapCells
  by_cases h1 : c = (0, 1)
  · subst h1; decide
  · by_cases h2 : c = (1, 0)
    · subst h2; decide
    · simp [h1, h2]

/-- `swapCells` maps the usable cells of the joint circuit (two columns, seven rows) to
    themselves. -/
theorem swapCells_mapsTo : Set.MapsTo swapCells fullCircuit.permCells fullCircuit.permCells := by
  -- the two exchanged cells are usable cells; the others are fixed
  intro c hc
  obtain ⟨h1, h2⟩ := hc
  have hs : fullCircuit.cs.permutation.columns.size = 2 := rfl
  rw [hs] at h1
  rw [fullCircuit_usable] at h2
  show (swapCells c).1 < fullCircuit.cs.permutation.columns.size ∧
    (swapCells c).2 < fullCircuit.usable
  rw [hs, fullCircuit_usable]
  unfold swapCells
  split_ifs
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨h1, h2⟩

/-- **The permutation is sound to use.** In words: on the joint circuit, `σ` (the exchange of
    `(a, 1)` and `(b, 0)`) is a bijection of the usable cells, `δ ≠ 0`, the two cosets `H` and
    `δ·H` are disjoint (`δ^16 ≠ 1`: `δ` has order 15), and neither permutation column is a
    simple-selector column.
    **Hypotheses.** None.
    **Does not say** anything about circuits with more than two permutation columns.
    **Used by** `full_keyOf`. -/
theorem full_permutationOk : PermutationOk fullCircuit where
  bij := by
    -- an involution mapping the cells to themselves is a bijection of them
    have hσ : fullCircuit.σ = swapCells := rfl
    rw [hσ]
    exact Set.InvOn.bijOn ⟨fun c _ => swapCells_swapCells c, fun c _ => swapCells_swapCells c⟩
      swapCells_mapsTo swapCells_mapsTo
  delta_ne_zero := by decide +kernel
  cosets := by
    intro i h0 hi
    have hs : fullCircuit.cs.permutation.columns.size = 2 := rfl
    rw [hs] at hi
    obtain rfl : i = 1 := by omega
    decide +kernel
  noSelector := by
    intro col hcol
    rw [fullCircuit_arrays.2.2.2] at hcol
    have h : col = advCol 0 ∨ col = advCol 1 := by simpa using hcol
    rcases h with rfl | rfl <;> rfl

/-- **The selectors are linear.** In words: the joint circuit's one gate queries no simple
    selector and is selector-free; the lookup's selector, input and table, and the trash
    argument's selector and constraint, query no simple-selector column (the circuit has none).
    **Hypotheses.** None.
    **Does not say** anything about circuits with simple selectors (SPEC §8 V3 plans a falsifier
    with one).
    **Used by** `full_keyOf`. -/
theorem full_selectorsLinear : SelectorsLinear fullCircuit := by
  -- each array is a literal of one element; each check is a closed Boolean computation
  obtain ⟨hg, hl, ht, -⟩ := fullCircuit_arrays
  refine ⟨?_, ?_, ?_⟩
  · intro g hg' Q hQ
    rw [hg, Array.mem_singleton] at hg'
    subst hg'
    have h1 : gate.polys = #[.product qQ (.sum (.product aQ aQ) (.negated iQ))] := rfl
    rw [h1, Array.mem_singleton] at hQ
    subst hQ
    rfl
  · intro L hL
    rw [hl, Array.mem_singleton] at hL
    subst hL
    refine ⟨rfl, ?_, ?_⟩
    · intro ins hins e he
      have h1 : lookupAT.inputExpressions = #[#[aQ]] := rfl
      rw [h1, Array.mem_singleton] at hins
      subst hins
      rw [Array.mem_singleton] at he
      subst he
      rfl
    · intro e he
      have h1 : lookupAT.tableExpressions = #[tQ] := rfl
      rw [h1, Array.mem_singleton] at he
      subst he
      rfl
  · intro T hT
    rw [ht, Array.mem_singleton] at hT
    subst hT
    refine ⟨rfl, ?_⟩
    intro e he
    have h1 : trashB.constraintExpressions = #[.product bQ (.sum bQ (.constant (-3)))] := rfl
    rw [h1, Array.mem_singleton] at he
    subst he
    rfl

/-- The lookup selector of the joint circuit is the constant 1, so it is boolean on every row
    for every assignment. Used by `full_keyOf`. -/
theorem full_lookupSelectorsBoolean : LookupSelectorsBoolean fullCircuit := by
  -- one lookup, whose selector denotes 1
  intro L hL chal inst w i _
  rw [fullCircuit_arrays.2.1, Array.mem_singleton] at hL
  subst hL
  exact Or.inr rfl

/-- `ω^i` for `i < n` takes each fixed column's value: the interpolants of the key are those of
    the circuit's columns. Checked by the kernel on the 3 × 16 values. -/
theorem full_fixed_values : ∀ c < 3, ∀ i < 2 ^ 4,
    Poly.eval (Poly.interp dom.omegaInv dom.n ((fixedValsOf true true true).getD c []))
      (dom.omega ^ i) = fullCircuit.fixed c i := by
  decide +kernel

/-- The sigma lists of the key take the labels of `σ` on the powers of `ω`. Checked by the
    kernel on the 2 × 16 values. -/
theorem full_sigma_values : ∀ j < 2, ∀ i < 2 ^ 4,
    Poly.eval (Poly.interp dom.omegaInv dom.n (sigmaVals.getD j []))
      (dom.omega ^ i) = fullCircuit.label (fullCircuit.σ (j, i)) := by
  decide +kernel

/-- The interpolant of fixed column `c < 3` is the key's coefficient list for it. -/
theorem full_fixedPoly (c : ℕ) (hc : c < 3) :
    fullCircuit.fixedPoly c =
      Poly.toPoly (Poly.interp dom.omegaInv dom.n ((fixedValsOf true true true).getD c [])) := by
  -- uniqueness of interpolation; the length is that of `List.range 16`
  unfold Circuit.fixedPoly
  exact interpolate_eq_toPoly omega_primitive _ (by simp [Poly.interp, dom])
    _ (full_fixed_values c hc)

/-- The sigma polynomial of permutation column `j < 2` is the key's coefficient list for it. -/
theorem full_sigmaPoly (j : ℕ) (hj : j < 2) :
    fullCircuit.sigmaPoly j =
      Poly.toPoly (Poly.interp dom.omegaInv dom.n (sigmaVals.getD j [])) := by
  -- as `full_fixedPoly`
  unfold Circuit.sigmaPoly
  exact interpolate_eq_toPoly omega_primitive _ (by simp [Poly.interp, dom])
    _ (full_sigma_values j hj)

/-- An `isOk` test that passes gives the value. -/
theorem exists_ok_of_isOk {α : Type} {r : Except Fault α} (h : isOk r = true) :
    ∃ a, r = .ok a := by
  cases r with
  | ok a => exact ⟨a, rfl⟩
  | error e => simp [isOk] at h

/-- The lookup of the joint key can be cut into chunks at degree 3. -/
theorem full_chunks : ∀ l ∈ vkFull.cs.lookups.toList, isOk (l.chunkByDegree vkFull.csDegree) = true := by
  decide +kernel

/-- **The joint key is the circuit's.** In words: `(setupOf true true true).vk` is the key of
    `fullCircuit` for the Solidity profile under the secret `tau`, with 16 powers: its constraint
    system, domain, degree, three fixed commitments and two sigma commitments are the circuit's,
    its shape is one the Reference reads as prescribed (the lookup chunks, the point sets, eight
    blinding rows), and the circuit meets the selector, query, booleanity, permutation and
    characteristic conditions. No field holds vacuously: the circuit has two permutation
    columns, one lookup and one trash argument.
    **Hypotheses.** None.
    **Does not say** anything about keys with two lookups, two chunks, simple selectors, user
    challenges or several phases (chapter I §5), nor about BLS12-381.
    **Used by** `jointWitness`, `full_keyOfAt` (for the shape). -/
theorem full_keyOf : KeyOf (G₂ := G) (Gₜ := G) fullCircuit Features.solidity tau 16 vkFull where
  -- strategy: field by field. The domain is the gate-only key's (`gate_keyOf.domain`); the
  -- commitments by interpolation (`full_fixedPoly`, `full_sigmaPoly`); the shape and the
  -- syntactic conditions by the kernel on the literal key; the argument conditions by the
  -- lemmas above.
  cs := rfl
  domain := gate_keyOf.domain
  degree := eq_ok_of_okIs (by decide +kernel)
  fixed := by
    -- the key's commitments are `com tau` of the interpolated columns; then `full_fixedPoly`
    intro c hc
    have hc3 : c < 3 := hc
    show ((#[qValsOf (csWith true true true), tVals, qtVals].map
      (Poly.interp dom.omegaInv dom.n)).map (com tau))[c]? = _
    rw [Array.getElem?_map, Array.getElem?_map, full_fixedPoly c hc3, commit_toPoly]
    interval_cases c <;> rfl
  adviceQueriesBound := by decide +kernel
  fixedQueriesBound := by decide +kernel
  permQueried := by decide +kernel
  fixedSize := by decide +kernel
  degreeBound := by decide +kernel
  sigma := by
    -- as `fixed`, with the two sigma lists
    intro j hj
    have hj2 : j < 2 := hj
    show ((sigmaVals.map (Poly.interp dom.omegaInv dom.n)).toArray.map (com tau))[j]? = _
    rw [Array.getElem?_map, List.getElem?_toArray, List.getElem?_map, full_sigmaPoly j hj2,
      commit_toPoly]
    interval_cases j <;> rfl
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
          chunks := fun l hl => exists_ok_of_isOk (full_chunks l hl)
          selectors := by decide +kernel
          counts := by decide +kernel
          evals := by decide +kernel }
      pointSets := by decide +kernel
      blinding := ⟨8, eq_ok_of_okIs (by decide +kernel), by decide⟩ }
  selectors := full_selectorsLinear
  queries := by
    unfold QueriesConsistent
    decide +kernel
  boolean := full_lookupSelectorsBoolean
  lookupWidth := by decide +kernel
  perm := full_permutationOk
  char := by decide +kernel

/-! ### Congruence of the key obligations under equal key data

`KeyShape`, `CountsAgree` and `PointSetsFixed` read only `vk.cs`, `vk.domain`, `vk.csDegree`
and the *sizes* of the commitment arrays, never the commitment values. These lemmas let the
key family `vkAt τ` inherit them from `vkFull`. -/

section KeyCongr
variable {vk vk' : VerifyingKey F G} {feat : Features}

/-- `permSets` depends only on the constraint system and the recorded degree. -/
theorem key_permSets_eq (hcs : vk.cs = vk'.cs) (hdeg : vk.csDegree = vk'.csDegree) :
    Midfall.Reference.Schedule.permSets vk = Midfall.Reference.Schedule.permSets vk' := by
  simp only [Midfall.Reference.Schedule.permSets, hcs, hdeg]

/-- `quotientLimbs` depends only on the domain. -/
theorem key_quotientLimbs_eq (hdom : vk.domain = vk'.domain) :
    Midfall.Reference.Schedule.quotientLimbs vk feat =
      Midfall.Reference.Schedule.quotientLimbs vk' feat := by
  simp only [Midfall.Reference.Schedule.quotientLimbs, hdom]

/-- `Schedule.blinding` depends only on the constraint system. -/
theorem key_blindingSched_eq (hcs : vk.cs = vk'.cs) :
    Midfall.Reference.Schedule.blinding vk = Midfall.Reference.Schedule.blinding vk' := by
  simp only [Midfall.Reference.Schedule.blinding, hcs]

/-- `helperCounts` depends only on the constraint system and the recorded degree. -/
theorem key_helperCounts_eq (hcs : vk.cs = vk'.cs) (hdeg : vk.csDegree = vk'.csDegree) :
    Midfall.Reference.Schedule.helperCounts vk =
      Midfall.Reference.Schedule.helperCounts vk' := by
  simp only [Midfall.Reference.Schedule.helperCounts, hcs, hdeg]

/-- `queryShape` depends only on the constraint system, domain, degree and commitment sizes. -/
theorem key_queryShape_eq (hcs : vk.cs = vk'.cs) (hdeg : vk.csDegree = vk'.csDegree)
    (hdom : vk.domain = vk'.domain)
    (hperm : vk.permutation.commitments.size = vk'.permutation.commitments.size) :
    Midfall.Reference.Schedule.queryShape vk feat =
      Midfall.Reference.Schedule.queryShape vk' feat := by
  simp only [Midfall.Reference.Schedule.queryShape,
    key_permSets_eq hcs hdeg, key_blindingSched_eq hcs, key_helperCounts_eq hcs hdeg,
    hcs, hdeg, hdom, hperm]

/-- `ProtocolPlan.ofKey` depends only on the constraint system, domain, degree and commitment
    sizes. -/
theorem key_ofKey_eq (hcs : vk.cs = vk'.cs) (hdeg : vk.csDegree = vk'.csDegree)
    (hdom : vk.domain = vk'.domain)
    (hperm : vk.permutation.commitments.size = vk'.permutation.commitments.size) :
    Midfall.Gen.ProtocolPlan.ofKey vk feat =
      Midfall.Gen.ProtocolPlan.ofKey vk' feat := by
  have hq := key_queryShape_eq (feat := feat) hcs hdeg hdom hperm
  simp only [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Reference.Schedule.permSets,
    Midfall.Reference.Schedule.quotientLimbs, Midfall.Reference.Schedule.blinding,
    Midfall.Reference.Schedule.helperCounts, hcs, hdeg, hdom, hperm, hq]

/-- `pointSetsAt` depends only on the domain and the query shape. -/
theorem key_pointSetsAt_eq (hdom : vk.domain = vk'.domain)
    (hq : Midfall.Reference.Schedule.queryShape vk feat =
      Midfall.Reference.Schedule.queryShape vk' feat) (x : F) :
    Midfall.Reference.Schedule.pointSetsAt vk feat x =
      Midfall.Reference.Schedule.pointSetsAt vk' feat x := by
  have hm : Midfall.Reference.Schedule.modelQuery vk x =
      Midfall.Reference.Schedule.modelQuery vk' x := by
    funext s
    simp only [Midfall.Reference.Schedule.modelQuery, hdom]
  simp only [Midfall.Reference.Schedule.pointSetsAt, hq, hm]

/-- `PointSetsFixed` depends only on the domain and the query shape. -/
theorem key_pointSetsFixed_iff (hdom : vk.domain = vk'.domain)
    (hq : Midfall.Reference.Schedule.queryShape vk feat =
      Midfall.Reference.Schedule.queryShape vk' feat) :
    Reference.PointSetsFixed vk feat ↔ Reference.PointSetsFixed vk' feat := by
  have h0 := key_pointSetsAt_eq (feat := feat) hdom hq 0
  have h1 := key_pointSetsAt_eq (feat := feat) hdom hq 1
  simp only [Reference.PointSetsFixed, Midfall.Reference.Schedule.pointSetCount, h0, h1]

/-- `CountsAgree` depends only on the constraint system, domain, degree and commitment sizes. -/
theorem key_countsAgree_iff (hcs : vk.cs = vk'.cs) (hdeg : vk.csDegree = vk'.csDegree)
    (hdom : vk.domain = vk'.domain)
    (hperm : vk.permutation.commitments.size = vk'.permutation.commitments.size) :
    Reference.CountsAgree vk feat ↔ Reference.CountsAgree vk' feat := by
  simp only [Reference.CountsAgree, Midfall.Reference.Schedule.fixedEvals,
    Midfall.Reference.Schedule.openedFixedQueries, Midfall.Reference.Schedule.quotientLimbs,
    hcs, hdeg, hdom, hperm]

/-- **Key shape is invariant under changing commitment values** when the circuit, domain,
    degree and commitment-array sizes are unchanged. -/
theorem key_shape_of_key_eq (hcs : vk.cs = vk'.cs) (hdeg : vk.csDegree = vk'.csDegree)
    (hdom : vk.domain = vk'.domain)
    (hperm : vk.permutation.commitments.size = vk'.permutation.commitments.size)
    (h : KeyShape vk feat) : KeyShape vk' feat := by
  have hq := key_queryShape_eq (feat := feat) hcs hdeg hdom hperm
  refine
    { trace :=
        { plan := rfl
          committed := h.trace.committed
          columns := by rw [← hcs]; exact h.trace.columns
          rotations := by rw [← hcs]; exact h.trace.rotations
          instances := by rw [← hcs]; exact h.trace.instances
          rows := by
            show vk'.domain.n = 2 ^ vk'.domain.k
            rw [← hdom]; exact h.trace.rows
          adviceSize := by rw [← hcs]; exact h.trace.adviceSize
          challengeSize := by rw [← hcs]; exact h.trace.challengeSize
          challenges := by rw [← hcs]; exact h.trace.challenges
          degree := by rw [← hdeg]; exact h.trace.degree
          chunks := by rw [← hcs, ← hdeg]; exact h.trace.chunks
          selectors := by rw [← hcs]; exact h.trace.selectors
          counts := (key_countsAgree_iff (feat := feat) hcs hdeg hdom hperm).mp h.trace.counts
          evals := by
            rw [← key_ofKey_eq (feat := feat) hcs hdeg hdom hperm]
            exact h.trace.evals }
      pointSets := (key_pointSetsFixed_iff (feat := feat) hdom hq).mp h.pointSets
      blinding := by
        rcases h.blinding with ⟨b, hb, hlt⟩
        refine ⟨b, ?_, ?_⟩
        · rw [← hcs]; exact hb
        · show b + 1 < vk'.domain.n
          rw [← hdom]; exact hlt }

end KeyCongr

/-- The joint key has two permutation commitments. -/
theorem vkFull_permSize : vkFull.permutation.commitments.size = 2 := by decide +kernel

/-- **The key family is the circuit's.** In words: for every setup secret `τ`, `vkAt τ` is the key
    of `fullCircuit` for the Solidity profile under `τ`, with 16 powers: same constraint system,
    domain, degree and shape as `vkFull`, with the three fixed and two sigma commitments taken
    under `τ`. This is the key family that T4's hypothesis `∀ τ, KeyOf …` asks for.
    **Hypotheses.** None (`τ` arbitrary).
    **Does not say** anything about keys with two lookups, two chunks, simple selectors, user
    challenges or several phases, nor about BLS12-381.
    **Used by** `full_keyOf_all` (T4's hypothesis). -/
theorem full_keyOfAt (τ : F) :
    KeyOf (G₂ := G) (Gₜ := G) fullCircuit Features.solidity τ 16 (vkAt τ) where
  -- strategy: as `full_keyOf`; the shape transfers by `key_shape_of_key_eq` since the
  -- commitment arrays of `vkAt τ` have the same sizes and the other key data is identical.
  cs := rfl
  domain := gate_keyOf.domain
  degree := eq_ok_of_okIs (by
    show okIs (csWith true true true).degree 3 = true
    decide +kernel)
  fixed := by
    -- the explicit array's entries are `com τ` of the interpolated columns
    intro c hc
    have hc3 : c < 3 := hc
    show (#[com τ (Poly.interp dom.omegaInv dom.n (qValsOf (csWith true true true))),
             com τ (Poly.interp dom.omegaInv dom.n tVals),
             com τ (Poly.interp dom.omegaInv dom.n qtVals)])[c]? = _
    rw [full_fixedPoly c hc3, commit_toPoly]
    interval_cases c <;> rfl
  adviceQueriesBound := full_keyOf.adviceQueriesBound
  fixedQueriesBound := full_keyOf.fixedQueriesBound
  permQueried := full_keyOf.permQueried
  fixedSize := by unfold vkAt; rfl
  degreeBound := by decide +kernel
  sigma := by
    intro j hj
    have hj2 : j < 2 := hj
    show (#[com τ (Poly.interp dom.omegaInv dom.n (sigmaVals.getD 0 [])),
             com τ (Poly.interp dom.omegaInv dom.n (sigmaVals.getD 1 []))])[j]? = _
    rw [full_sigmaPoly j hj2, commit_toPoly]
    interval_cases j <;> rfl
  fits := le_refl _
  shape := by
    have hperm : vkFull.permutation.commitments.size =
        (vkAt τ).permutation.commitments.size := by
      have h1 : (vkAt τ).permutation.commitments.size = 2 := rfl
      rw [vkFull_permSize, h1]
    exact key_shape_of_key_eq (feat := Features.solidity) (vk := vkFull) (vk' := vkAt τ)
      rfl rfl rfl hperm full_keyOf.shape
  selectors := full_selectorsLinear
  queries := by
    unfold QueriesConsistent
    decide +kernel
  boolean := full_lookupSelectorsBoolean
  lookupWidth := by decide +kernel
  perm := full_permutationOk
  char := by decide +kernel

/-- **The key family satisfies T4's hypothesis.** For every `τ`, `vkAt τ` is a key of
    `fullCircuit` with 16 powers under `τ`. -/
theorem full_keyOf_all :
    ∀ τ : F, KeyOf (G₂ := G) (Gₜ := G) fullCircuit Features.solidity τ 16 (vkAt τ) :=
  full_keyOfAt

/-- The environment's `δ` is the joint circuit's. Used by `jointWitness`. -/
theorem full_deltaOf : DeltaOf env fullCircuit := rfl

/-- **The byte-level verifier accepts the joint proof.** In words: `Reference.verify`, on the
    wire bytes of `fullLit`, the joint key, the toy environment and hash, the parameters on
    `tau` and the public inputs `[4, 9, 25]`, returns `ok`.
    **Hypotheses.** None.
    **Does not say** that `fullLit` is the fixture's output (the former link was removed, C23);
    nothing about soundness.
    **Used by** `jointWitness`.
    **Proof.** Not a second kernel run of the verifier: the message-level verdict
    `full_accepts_lit` gives a pairing input (`prepareMsgs_of_verifyMsgs_ok`); the message kinds
    of `fullLit` are the key's schedule (kernel); then the main package's `schedWire_schedule`
    reads the wire bytes back as `fullLit` and `verify_iff_msgs` concludes. -/
theorem full_verify_accepts :
    Reference.verify (Gₜ := G) env toyHash Features.solidity params vkFull inst
      (Reference.msgsWire env fullLit) = .ok () := by
  obtain ⟨g, hg, -⟩ :=
    Reference.prepareMsgs_of_verifyMsgs_ok _ _ _ _ _ _ _ full_accepts_lit
  have hk : fullLit.map Lowering.Msg.slot = Reference.schedule vkFull Features.solidity := by
    decide +kernel
  exact (Reference.verify_iff_msgs _ _ _ _ _ _ _ gate_envOk.codec.compressedRoundtrip).mpr
    ⟨fullLit, Reference.Schedule.schedWire_schedule gate_envOk.dummy gate_envOk.small
      gate_envOk.codec _ _ _ inst fullLit g hk hg, full_accepts_lit⟩

/-- **The byte-level verifier accepts the forged proof.** In words: `Reference.verify`, on the
    wire bytes of `forgedLit`, the joint key, the toy environment and hash, the parameters on
    `tau` and the false inputs `instFalse = [4, 9, 17]`, returns `ok`.
    **Hypotheses.** None.
    **Does not say** anything when the setup secret is not known (`SrsOf` fails, `SrsForge`).
    **Used by** `full_knownSecretForgery`.
    **Proof.** As `full_verify_accepts`, from `forged_accepts_lit` and the message kinds. -/
theorem full_forge_verify_accepts :
    Reference.verify (Gₜ := G) env toyHash Features.solidity params vkFull instFalse
      (Reference.msgsWire env forgedLit) = .ok () := by
  obtain ⟨g, hg, -⟩ :=
    Reference.prepareMsgs_of_verifyMsgs_ok _ _ _ _ _ _ _ forged_accepts_lit
  have hk : forgedLit.map Lowering.Msg.slot = Reference.schedule vkFull Features.solidity := by
    decide +kernel
  exact (Reference.verify_iff_msgs _ _ _ _ _ _ _ gate_envOk.codec.compressedRoundtrip).mpr
    ⟨forgedLit, Reference.Schedule.schedWire_schedule gate_envOk.dummy gate_envOk.small
      gate_envOk.codec _ _ _ instFalse forgedLit g hk hg, forged_accepts_lit⟩

/-- **The witness satisfies the joint circuit.** In words: with public inputs `[4, 9, 25]`, the
    assignment `(a, b)` of the joint run satisfies the gate `q·(a² − inst) = 0` on all sixteen
    rows, the copy constraint (`a₁ = b₀ = 3`, and every other usable cell equals itself), the
    lookup (each of `a₀ … a₆ ∈ {2, 3, 5, 0}` is a table value of a usable row) and the trash
    argument (`b ∈ {0, 3}` on rows 0 to 2, where `qt = 1`).
    **Hypotheses.** None. The challenge values `#[]` are irrelevant (no expression reads one).
    **Does not say** that the accepted proof `fullLit` was made from this witness (that link was
    removed, C23); T8 does not ask for `Satisfied`.
    **Used by** nothing yet (T3's first disjunct, T4). -/
theorem full_satisfied : fullCircuit.Satisfied #[] inst fullAssignment where
  gates := by decide +kernel
  copies := by
    -- the usable cells are two columns of seven rows: a finite check by the kernel
    have h : ∀ a < 2, ∀ b < 7, fullCircuit.cell inst fullAssignment (fullCircuit.σ (a, b)) =
        fullCircuit.cell inst fullAssignment (a, b) := by decide +kernel
    intro c hc
    obtain ⟨h1, h2⟩ := hc
    have hs : fullCircuit.cs.permutation.columns.size = 2 := rfl
    rw [hs] at h1
    rw [fullCircuit_usable] at h2
    exact h c.1 h1 c.2 h2
  lookup := by decide +kernel
  trash := by decide +kernel

/-- `17` is not a square in `F = ZMod 7681`: the same kernel check as `Stated.not_square_17`,
    stated here because `FullCore` is imported before `Stated`. -/
theorem not_square_17_core : ∀ a : F, a * a ≠ 17 := by
  -- the kernel runs through the 7681 elements; the list is deeper than the default limit
  set_option maxRecDepth 100000 in decide +kernel

/-- Row 2 of fixed column `q` is `1`: row 2 is a usable row of `fullCircuit`. -/
theorem fullCircuit_fixed_row2 : fullCircuit.fixed 0 2 = 1 := by decide +kernel

/-- Row 2 rotated by `cur` is row 2. -/
theorem fullCircuit_rotRow_row2 : fullCircuit.rotRow 2 Rotation.cur = 2 := by decide +kernel

/-- **The false inputs have no witness.** In words: no assignment satisfies `fullCircuit` at
    public inputs `instFalse = [4, 9, 17]` and the empty challenge vector. On row 2 the gate
    `q·(a² − inst)` is `a² − 17`, and `17` is not a square (`not_square_17_core`).
    **Hypotheses.** None.
    **Does not say** anything about other public inputs; `full_satisfied` gives a witness for
    `[4, 9, 25]`.
    **Used by** `full_knownSecretForgery`. -/
theorem full_no_satisfied_false : ∀ w : Assignment F,
    ¬ fullCircuit.Satisfied #[] instFalse w := by
  intro w hs
  have hmem : gate ∈ fullCircuit.cs.gates := by
    rw [fullCircuit_arrays.1]
    simp
  have hp : (Expression.product qQ (.sum (.product aQ aQ) (.negated iQ))) ∈ gate.polys := by
    rw [show gate.polys = #[.product qQ (.sum (.product aQ aQ) (.negated iQ))] from rfl]
    simp
  have hgate := hs.gates gate hmem _ hp 2 (by decide)
  have hden : fullCircuit.denote #[] instFalse w 2
      (.product qQ (.sum (.product aQ aQ) (.negated iQ))) =
      w.advice 0 2 * w.advice 0 2 - 17 := by
    simp [Circuit.denote, qQ, aQ, iQ, fullCircuit_rotRow_row2, fullCircuit_fixed_row2,
      instCol, instFalse, sub_eq_add_neg]
  rw [hden] at hgate
  have h17 : w.advice 0 2 * w.advice 0 2 = 17 := sub_eq_zero.mp hgate
  exact not_square_17_core (w.advice 0 2) h17

/-- **T8's forgery with a known secret, for every record.** In words: at `Layers.ofLayers pend`,
    for the toy joint circuit `fullCircuit` and the false inputs `instFalse = [4, 9, 17]`, the
    hypotheses hold and the byte-level verifier accepts `forgedLit`, while no assignment
    satisfies the circuit at the derived user challenges (`ChallengeFree` reduces them to `#[]`).
    **Hypotheses.** None (`pend` arbitrary; the theorem reads only `L.challenges`, filled by
    `Abs.challenges`).
    **Does not say** anything about BLS12-381 or about a prover who does not know `tau`.
    **Used by** nothing yet (headlines at `Layers.ofLayers`).
    **Proof.** `knownSecretForgery_of_challengeFree` applied to `fullCircuit`, `forgedLit`,
    `full_keyOf`, `full_forge_verify_accepts`, `full_no_satisfied_false` and
    `fullCircuit_challengeFree`. -/
theorem full_knownSecretForgery (pend : Midfall.Security.Assembly.Pending 7681 G G G) :
    Statements.KnownSecretForgery (Layers.ofLayers pend) :=
  Midfall.Security.Assembly.knownSecretForgery_of_challengeFree (Layers.ofLayers pend)
    ⟨env, toyHash, Features.solidity, params, vkFull, tau, 16, fullCircuit, instFalse, forgedLit,
      fullCircuit_challengeFree, gate_envOk, full_deltaOf, gate_srsOf, full_keyOf,
      full_forge_verify_accepts, full_no_satisfied_false⟩

/-- **T8, the joint witness.** In words: at `p = 7681`, on the toy group, there are an
    environment, a hash, a profile, parameters, a key, a secret, a setup length, a circuit with
    a permutation column, a lookup and a trash argument, public inputs and a proof such that
    every hypothesis the headlines put on them holds (`EnvOk`, `DeltaOf`, `SrsOf`, `KeyOf`,
    `inst.size ≤ n`) and the byte-level Reference verifier accepts the proof.
    **Hypotheses.** None.
    **Does not say** anything about BLS12-381, the real Keccak, or the configurations the toy
    does not cover (two gates, two lookups, two chunks, two phases, user challenges, simple
    selectors, the accumulator: chapter I §5).
    **Used by** nothing yet (`Statements.All`).
    **Proof.** The witnesses are the joint run's: `env`, `toyHash`, the Solidity profile,
    `params`, `(setupOf true true true).vk`, `tau`, 16, `fullCircuit`, `[4, 9, 25]`, `fullLit`;
    `gate_envOk` and `gate_srsOf` (the environment and the parameters are the gate-only run's),
    `full_deltaOf`, `full_keyOf`, `full_verify_accepts`; the four size conditions by `decide`. -/
theorem jointWitness : Statements.JointWitness (p := 7681) (G₁ := G) (G₂ := G) (Gₜ := G) :=
  ⟨env, toyHash, Features.solidity, params, vkFull, tau, 16, fullCircuit, inst, fullLit,
    gate_envOk, full_deltaOf, gate_srsOf, full_keyOf, by decide, by decide, by decide, by decide,
    full_verify_accepts⟩

end Midfall.Security.Witness
