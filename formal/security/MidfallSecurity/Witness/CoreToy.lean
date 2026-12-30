import MidfallSecurity.Statements
import MidfallSecurity.Witness.GateAccept

/-!
# Witness.CoreToy: Core's hypotheses hold on the gate-only toy instance

## Purpose
Layer I (non-vacuity, T8), task W3.3 of `DELEGATION.md` §3: the hypotheses that the headline
statements put on the environment, the setup and the key (`EnvOk`, `SrsOf`, `KeyOf`, `DeltaOf`,
`Core/Key.lean`) and the relation (`Circuit.Satisfied`, `Core/Relation.lean`) are satisfiable,
together, on the gate-only instance of `Gate.lean` whose proof the Reference verifier accepts
(`GateAccept.lean`). So the headlines are not vacuous for want of a key (SPEC §8 V1).

## Main definitions
* `gateCircuit`: the circuit of `Gate.lean` as a Core `Circuit` (constraint system `cs`,
  `k = 4`, `ω = 7098`, `δ = 17^512`, the fixed column `q`, `σ` the identity).
* `gateAssignment`: the witness `aVals` as a Core `Assignment`.
* `Poly.toPoly`: a coefficient list as a Mathlib polynomial.

## Main statements
* `toyCodec_laws`: the toy codec satisfies all eight codec laws, for every prime below the
  BLS12-381 base modulus.
* `gate_envOk`, `gate_srsOf`, `gate_deltaOf`: the environment, the parameters and the
  environment's `δ` are as the statements require.
* `gate_keyOf`, `gate_keyOf_lit`: `vk` (and its literal form `vkLit`) is the key of
  `gateCircuit` for the Solidity profile under the secret `tau`, with 16 powers.
* `gate_satisfied`: the witness satisfies the circuit for the public inputs `[4, 9, 25]`.
* `gate_jointWitness`: T8 without its argument conditions (`JointWitnessAnyCircuit`) holds at
  `p = 7681` on the toy group; T8 itself (since C9) needs the joint key and is proved in
  `FullCore.lean` (`jointWitness`).

## Proof strategy
Everything about the key is a computation on literals, decided by the kernel
(`decide +kernel`), except two pieces of mathematics:
1. the fixed commitment: Core commits to the Lagrange interpolant of the column
   (`Circuit.fixedPoly`, noncomputable), the key to `qPoly`, a coefficient list. Uniqueness of
   interpolation (`Lagrange.eq_interpolate_of_eval_eq`) identifies the two once the kernel has
   checked that `qPoly` takes the column's sixteen values on the powers of `ω`
   (`interpolate_eq_toPoly`);
2. the codec laws: the byte round trips of the main package (`bytesToNatBE_natToBytesBE`,
   `natToBytesLE_bytesToNatLE`, `natToBytesBE_split`), as for `logCodec` in
   `Spec/Assumptions/Codec.lean`.

## Assumptions
None.

## References
SECURITY-SPEC §5.5 to §5.7, §8 V1; chapter `docs/security/I-nonvacuity.md` §6 item 2;
`Spec/Assumptions/Codec.lean` (`logCodec_laws`, the same laws at `p = 17`).
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2 Polynomial

/-! ## Coefficient lists as polynomials -/

section Poly

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The polynomial whose coefficients are the list `l`, lowest degree first: the Mathlib reading
    of the fixture's `Poly` lists. -/
noncomputable def Poly.toPoly (l : List (Fr p)) : (Fr p)[X] :=
  l.foldr (fun c acc => C c + X * acc) 0

/-- The fixture's Horner evaluation is Mathlib's evaluation. -/
theorem Poly.eval_toPoly (l : List (Fr p)) (z : Fr p) :
    (Poly.toPoly l).eval z = Poly.eval l z := by
  induction l with
  | nil => simp [Poly.toPoly, Poly.eval]
  | cons c l ih =>
      simp only [Poly.toPoly, Poly.eval, List.foldr_cons, eval_add, eval_C, eval_mul, eval_X] at *
      rw [ih]

/-- Coefficient `m` of `toPoly l` is entry `m` of `l` (zero past the end). -/
theorem Poly.coeff_toPoly (l : List (Fr p)) (m : ℕ) : (Poly.toPoly l).coeff m = l.getD m 0 := by
  induction l generalizing m with
  | nil => simp [Poly.toPoly]
  | cons c l ih =>
      cases m with
      | zero => simp [Poly.toPoly]
      | succ m =>
          have := ih m
          simp only [Poly.toPoly, List.foldr_cons, coeff_add, coeff_C, coeff_X_mul] at this ⊢
          simp [this]

/-- `toPoly l` has degree below the length of `l`. -/
theorem Poly.degree_toPoly_lt (l : List (Fr p)) : (Poly.toPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [Poly.coeff_toPoly]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hm]

/-- **Interpolation of a coefficient list.** If the list `f`, of length at most `n`, takes the
    values `r i` on the powers `ω ^ i` (`i < n`) of a primitive `n`-th root of unity, then the
    Lagrange interpolant of `r` on those powers is `toPoly f`. Used for `KeyOf.fixed`. -/
theorem interpolate_eq_toPoly {n : ℕ} {ω : Fr p} (hω : IsPrimitiveRoot ω n) (f : List (Fr p))
    (hlen : f.length ≤ n) (r : ℕ → Fr p) (hval : ∀ i < n, Poly.eval f (ω ^ i) = r i) :
    Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) r = Poly.toPoly f := by
  -- Uniqueness of interpolation: the powers are distinct (primitive root), `toPoly f` has
  -- degree below `n` and the right values.
  refine (Lagrange.eq_interpolate_of_eval_eq r ?_ ?_ ?_).symm
  · intro i hi j hj hij
    exact hω.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · rw [Finset.card_range]
    exact lt_of_lt_of_le (Poly.degree_toPoly_lt f) (by exact_mod_cast hlen)
  · intro i hi
    rw [Poly.eval_toPoly]
    exact hval i (Finset.mem_range.mp hi)

/-- In the toy group, `gsmul s` sends the point of logarithm `x` to the point of logarithm
    `s * x`. -/
theorem gsmul_toy (s x : Fr p) :
    gsmul s (Multiplicative.ofAdd x : ToyG p) = Multiplicative.ofAdd (s * x) := rfl

/-- The Core commitment of `toPoly f` is the fixture's `com`. -/
theorem commit_toPoly (τ : Fr p) (f : List (Fr p)) :
    commit (G₁ := ToyG p) (G₂ := ToyG p) (Gₜ := ToyG p) τ (Poly.toPoly f) = com τ f := by
  show gsmul _ (Multiplicative.ofAdd 1 : ToyG p) = _
  rw [gsmul_toy, mul_one, Poly.eval_toPoly]
  rfl

end Poly

/-! ## The codec laws -/

section Codec

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- A big-endian encoding has the width asked for (as `logWrite_size`). -/
theorem natToBytesBE_size' (n len : ℕ) : (natToBytesBE n len).size = len := by
  unfold natToBytesBE
  rw [ByteArray.size]
  simp [Array.length_toList, Midfall.Assumptions.natToBytesLowFirst_size]

/-- **Writing back what was read, big-endian, at the width of the string.** A copy of
    `Midfall.Witness.natToBytesBE_bytesToNatBE` (`Proofs/Witness/Bytes.lean`), whose module is
    not imported here (it pulls in the curve witness); the proof is the same: the little-endian
    round trip `natToBytesLE_bytesToNatLE` on the reversed string. -/
theorem natToBytesBE_bytesToNatBE' (b : Bytes) : natToBytesBE (bytesToNatBE b) b.size = b := by
  set c : Bytes := ByteArray.mk b.data.toList.reverse.toArray with hc
  have hs : c.size = b.size := by rw [ByteArray.size, ByteArray.size]; simp
  have hv : bytesToNatLE c = bytesToNatBE b := by
    unfold bytesToNatLE
    apply congrArg bytesToNatBE
    apply ByteArray.ext
    simp [hc]
  have h := Midfall.Assumptions.natToBytesLE_bytesToNatLE c
  rw [hv, hs] at h
  apply ByteArray.ext
  show ((natToBytesLE (bytesToNatBE b) b.size).data.toList.reverse).toArray = b.data
  rw [h]
  simp [hc]

/-- Reading `n` bytes: a string of the right width and value below `p` decodes to the point
    of that logarithm, whose encoding is the string. -/
theorem toyRead_some {n : ℕ} {b : Bytes} {P : ToyG p} (h : toyRead n b = some P) :
    natToBytesBE (ZMod.val (Multiplicative.toAdd P)) n = b := by
  unfold toyRead at h
  split at h
  · rename_i hb
    cases h
    show natToBytesBE (ZMod.val ((bytesToNatBE b : ℕ) : ZMod p)) n = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb.2, ← hb.1]
    exact natToBytesBE_bytesToNatBE' b
  · cases h

/-- Writing then reading `n` bytes gives the point back, when `p ≤ 256 ^ n`. -/
theorem toyRead_write {n : ℕ} (hn : p ≤ 256 ^ n) (Q : ToyG p) :
    toyRead n (natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n) = some Q := by
  have hval : ZMod.val (Multiplicative.toAdd Q) < p := ZMod.val_lt _
  have hread : bytesToNatBE (natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n) =
      ZMod.val (Multiplicative.toAdd Q) := by
    rw [bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hval hn)]
  have hsize : (natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n).size = n :=
    natToBytesBE_size' _ _
  rw [toyRead, hread, ite_eq_left_of_eq_true _ _ (eq_true ⟨hsize, hval⟩), ZMod.natCast_zmod_val]
  rfl

/-- **The toy codec is lawful.** In words: the codec that writes a point of `ToyG p` as its
    logarithm (48 bytes compressed, 128 bytes absorbed) satisfies the eight laws of
    `G1CodecLaws`.
    **Hypotheses.** `hp : p < pBase`: the logarithm must fit as the `y` coordinate of the
    EIP-2537 frame (`eipShape`), and then also in 48 bytes.
    **Does not say** anything about the BLS12-381 codec, whose laws remain an assumption.
    **Used by** `gate_envOk`. -/
theorem toyCodec_laws (hp : p < Midfall.Assumptions.pBase) :
    Midfall.Assumptions.G1CodecLaws (toyCodec (p := p)) := by
  -- the base modulus fits in 48 bytes, so every logarithm does
  have hb : Midfall.Assumptions.pBase < 256 ^ 48 := by
    unfold Midfall.Assumptions.pBase; norm_num
  have h48 : p ≤ 256 ^ 48 := le_of_lt (lt_trans hp hb)
  have hc : p ≤ 256 ^ g1CompressedWidth := h48
  have he : p ≤ 256 ^ g1EipWidth :=
    le_trans h48 (Nat.pow_le_pow_right (by norm_num) (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun b P h => toyRead_some (n := g1EipWidth) h
  · exact fun b P h => toyRead_some (n := g1CompressedWidth) h
  · intro Q
    dsimp only [toyCodec]
    exact toyRead_write he Q
  · intro Q
    dsimp only [toyCodec]
    exact toyRead_write hc Q
  · -- the frame with `x = 0` and `y` the logarithm, as `logWrite_frame`
    intro Q hQ
    have h0 : ZMod.val (Multiplicative.toAdd Q) ≠ 0 := fun h => hQ (by
      have := ZMod.natCast_zmod_val (Multiplicative.toAdd Q)
      rw [h, Nat.cast_zero] at this
      exact Multiplicative.toAdd.injective this.symm)
    have hlt : ZMod.val (Multiplicative.toAdd Q) < 256 ^ 48 :=
      Nat.lt_of_lt_of_le (ZMod.val_lt _) h48
    have h1 := natToBytesBE_split 0 (ZMod.val (Multiplicative.toAdd Q)) 48 hlt 80
    have h2 := natToBytesBE_split 0 0 16 (by decide) 64
    have h3 := natToBytesBE_split 0 0 48 (by decide) 16
    rw [Nat.zero_mul, Nat.zero_add] at h1 h2 h3
    refine ⟨0, _, by decide, Nat.lt_trans (ZMod.val_lt _) hp, fun h => h0 h.2, ?_⟩
    dsimp only [toyCodec]
    rw [show g1EipWidth = 48 + 80 from rfl, h1, h2, h3]
  · dsimp only [toyCodec]
    rw [show Multiplicative.toAdd (1 : ToyG p) = 0 from rfl, ZMod.val_zero]
    rfl
  · exact fun Q => natToBytesBE_size' _ _
  · exact fun Q => natToBytesBE_size' _ _

end Codec

/-! ## The gate-only instance -/

/-- The circuit of `Gate.lean` as a Core circuit: its constraint system, `n = 2 ^ 4`, the
    domain's generator, the environment's `δ`, the fixed column `q` (`qVals`) and, since there
    is no permutation column, the identity for `σ`. -/
def gateCircuit : Circuit F :=
  { cs := cs, k := 4, ω := dom.omega, δ := delta,
    fixed := fun c i => if c = 0 then qVals.getD i 0 else 0,
    σ := id }

/-- The witness of `Gate.lean`: advice column 0 is `aVals`, every other column is zero. -/
def gateAssignment : Assignment F :=
  ⟨fun c i => if c = 0 then aVals.getD i 0 else 0⟩

/-- **The environment is admissible.** In words: the toy environment `env` (toy codec, the
    constants of `ZMod 7681`, `δ = 17^512`, no dummy queries) with the Solidity profile
    satisfies `EnvOk`.
    **Hypotheses.** None.
    **Does not say** anything about the deployed environment.
    **Used by** `gate_jointWitness`. -/
theorem gate_envOk : EnvOk env Features.solidity where
  small := by norm_num
  codec := toyCodec_laws (by unfold Midfall.Assumptions.pBase; norm_num)
  dummy := rfl
  committed := rfl

/-- **The parameters are the setup's.** `params` is `[1]₂, [tau]₂` in the toy group. Used by
    `gate_jointWitness`. -/
theorem gate_srsOf : SrsOf (G₁ := G) (G₂ := G) (Gₜ := G) tau params := by
  show _ = ParamsVerifierKZG.ofParams (Multiplicative.ofAdd 1) (gsmul tau (Multiplicative.ofAdd 1))
  rw [gsmul_toy, mul_one]
  rfl

/-- The environment's `δ` is the circuit's. Used by `gate_jointWitness`. -/
theorem gate_deltaOf : DeltaOf env gateCircuit := rfl

/-- `ω = 7098` has order exactly 16 in `ZMod 7681`. -/
theorem omega_primitive : IsPrimitiveRoot dom.omega (2 ^ 4) := by
  -- the fifteen smaller powers are checked by the kernel
  have h : ∀ l < 2 ^ 4, 0 < l → dom.omega ^ l ≠ 1 := by decide +kernel
  exact IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel) (fun l h0 hl => h l hl h0)

/-- A Boolean test `r = .ok a` for a result whose error type has no decidable equality. -/
def okIs {α : Type} [BEq α] (r : Except Fault α) (a : α) : Bool :=
  match r with
  | .ok b => b == a
  | .error _ => false

/-- `okIs r a` decides `r = .ok a`. -/
theorem eq_ok_of_okIs {α : Type} [BEq α] [LawfulBEq α] {r : Except Fault α} {a : α}
    (h : okIs r a = true) : r = .ok a := by
  cases r with
  | ok b => simp only [okIs, beq_iff_eq] at h; rw [h]
  | error e => simp [okIs] at h

/-- The interpolant of the fixed column `q` is the key's `qPoly`. -/
theorem gate_fixedPoly : gateCircuit.fixedPoly 0 = Poly.toPoly qPoly := by
  -- uniqueness of interpolation; the sixteen values are checked by the kernel
  unfold Circuit.fixedPoly
  exact interpolate_eq_toPoly omega_primitive qPoly (by decide +kernel) _ (by decide +kernel)

/-- **The key is the circuit's.** In words: `vk` of `Gate.lean` is the key of `gateCircuit` for
    the Solidity profile under the secret `tau`, with a setup of 16 powers: its constraint
    system, domain, degree and fixed commitment are the circuit's, its shape is one the Reference
    reads as prescribed, and the circuit meets the selector, query, booleanity, permutation and
    characteristic conditions.
    **Hypotheses.** None.
    **Does not say** that the key covers a permutation, a lookup or a trash argument (it has
    none: those fields hold vacuously), nor anything about keys of other circuits.
    **Used by** `gate_keyOf_lit`. -/
theorem gate_keyOf : KeyOf (G₂ := G) (Gₜ := G) gateCircuit Features.solidity tau 16 vk where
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
    show some (com tau qPoly) = some (commit tau (gateCircuit.fixedPoly 0))
    rw [gate_fixedPoly, commit_toPoly]
  adviceQueriesBound := by decide +kernel
  fixedQueriesBound := by decide +kernel
  permQueried := by decide +kernel
  fixedSize := by decide +kernel
  degreeBound := by decide +kernel
  sigma := by
    intro j hj
    have h0 : gateCircuit.cs.permutation.columns.size = 0 := rfl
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
            have h0 : vk.cs.lookups.toList = [] := rfl
            rw [h0] at hl
            exact absurd hl (List.not_mem_nil)
          selectors := by decide +kernel
          counts := by decide +kernel
          evals := by decide +kernel }
      pointSets := by decide +kernel
      blinding := ⟨6, eq_ok_of_okIs (by decide +kernel), by decide⟩ }
  selectors := by
    -- one gate with one polynomial and no simple selector; no lookup, no trash argument
    refine ⟨?_, ?_, ?_⟩
    · intro g hg Q hQ
      have h0 : gateCircuit.cs.gates = #[gate] := rfl
      rw [h0, Array.mem_singleton] at hg
      subst hg
      have h1 : gate.polys = #[.product qQ (.sum (.product aQ aQ) (.negated iQ))] := rfl
      rw [h1, Array.mem_singleton] at hQ
      subst hQ
      rfl
    · intro L hL
      have h0 : gateCircuit.cs.lookups = #[] := rfl
      rw [h0] at hL
      exact absurd hL (by simp)
    · intro T hT
      have h0 : gateCircuit.cs.trashcans = #[] := rfl
      rw [h0] at hT
      exact absurd hT (by simp)
  queries := by
    unfold QueriesConsistent
    decide +kernel
  boolean := by
    intro L hL
    have h0 : gateCircuit.cs.lookups = #[] := rfl
    rw [h0] at hL
    exact absurd hL (by simp)
  lookupWidth := by decide +kernel
  perm :=
    { bij := by
        have : gateCircuit.permCells = ∅ := by
          ext c
          simp only [Circuit.permCells, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h0 : gateCircuit.cs.permutation.columns.size = 0 := rfl
          omega
        rw [this]
        exact Set.bijOn_empty _
      delta_ne_zero := by decide +kernel
      cosets := by
        intro i _ hi
        have h0 : gateCircuit.cs.permutation.columns.size = 0 := rfl
        omega
      noSelector := by
        intro col hcol
        have h0 : gateCircuit.cs.permutation.columns = #[] := rfl
        rw [h0] at hcol
        exact absurd hcol (by simp) }
  char := by decide +kernel

/-- The key with its fixed commitment as a numeral is the same key. -/
theorem vk_eq_vkLit : vk = vkLit := by
  have h : com tau qPoly = Multiplicative.ofAdd 5105 := by decide +kernel
  unfold vk vkLit
  rw [h]

/-- `gate_keyOf` for `vkLit`, the key of the kernel-checked run `gate_verify_accepts`. -/
theorem gate_keyOf_lit : KeyOf (G₂ := G) (Gₜ := G) gateCircuit Features.solidity tau 16 vkLit :=
  vk_eq_vkLit ▸ gate_keyOf

/-- **The witness satisfies the circuit.** In words: with public inputs `[4, 9, 25]`, the
    assignment `aVals` satisfies every gate on every row (`q·(a² − inst) = 0`), and the copy,
    lookup and trash conditions (vacuous: the circuit has none).
    **Hypotheses.** None. The challenge values `#[]` are irrelevant (the gate reads none).
    **Does not say** anything about the circuits with a permutation, a lookup or a trash
    argument (`Full.lean`); for the joint circuit see `FullCore.full_satisfied`.
    **Used by** nothing yet (T3's first disjunct, T4). -/
theorem gate_satisfied : gateCircuit.Satisfied #[] inst gateAssignment where
  gates := by decide +kernel
  copies := by
    intro c hc
    have h0 : gateCircuit.cs.permutation.columns.size = 0 := rfl
    have := hc.1
    omega
  lookup := by
    intro L hL
    have h0 : gateCircuit.cs.lookups = #[] := rfl
    rw [h0] at hL
    exact absurd hL (by simp)
  trash := by
    intro T hT
    have h0 : gateCircuit.cs.trashcans = #[] := rfl
    rw [h0] at hT
    exact absurd hT (by simp)

/-- **The joint witness without the argument conditions**: T8 as it was stated before proposal
    C9 (2026-12-27), kept for the gate-only witness below. Every hypothesis the headlines put on
    an environment, a key, a circuit and a proof holds, and the byte-level Reference verifier
    accepts, for some circuit, which may have no permutation, lookup or trash argument. Weaker
    than `Statements.JointWitness`, which asks for one of each. -/
def JointWitnessAnyCircuit (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] : Prop :=
  ∃ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p))
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    EnvOk E F ∧ DeltaOf E C ∧ SrsOf (P := P) τ params ∧ KeyOf (P := P) C F τ N vk ∧ inst.size ≤ C.n ∧
    Midfall.Reference.verify (Gₜ := Gₜ) E H F params vk inst (Midfall.Reference.msgsWire E ms) = .ok ()

/-- **The joint witness (V1), on the gate-only key.** In words: there are an environment, a
    hash, a profile, parameters, a key, a secret, a setup length, a circuit, public inputs and a
    proof such that every hypothesis the headlines put on them holds (`EnvOk`, `DeltaOf`,
    `SrsOf`, `KeyOf`, `inst.size ≤ n`) and the byte-level Reference verifier accepts the proof.
    **Hypotheses.** None.
    **Does not say** that the hypotheses are satisfiable together with a permutation, a lookup
    or a trash argument (V2): the circuit has a single gate. Since proposal C9 that is what
    `Statements.JointWitness` (T8) asks for, so this theorem no longer proves T8; it proves
    `JointWitnessAnyCircuit`. T8 is proved on the joint key in `FullCore.lean`
    (`jointWitness`).
    **Used by** nothing yet. -/
theorem gate_jointWitness : JointWitnessAnyCircuit 7681 G G G :=
  ⟨env, toyHash, Features.solidity, params, vkLit, tau, 16, gateCircuit, inst, msgsLit,
    gate_envOk, gate_deltaOf, gate_srsOf, gate_keyOf_lit, by decide, gate_verify_accepts⟩

end Midfall.Security.Witness
