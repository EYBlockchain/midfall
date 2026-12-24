import Midfall.Spec.Exclusions
import MidfallSecurity.Accumulator.Local

/-!
# Accumulator.Fold: the pairing defect of an accumulator, and T5 (deferred-check soundness)

## What this file is
The pairing defect of a `KzgAcc`, its behaviour under the Reference's `accumulate`, `collapse`,
`trivial` and `fromDualMsm` (`Midfall/Reference/Exec/Accumulator.lean`), and T5 as a count of
bad folding scalars.

## What it is for
T5 (SECURITY-SPEC §7.5): if a fold passes `KzgAcc.check`, every folded accumulator passes,
unless the folding scalar lies in a set of at most `batchErr` values fixed by the inputs.
Used by `Accumulator/Outer.lean` (verify_final) and `Accumulator/Ivc.lean` (the step's fold).

## Where it sits
Imports `Spec/Exclusions` (`pairingDefect`) and `Accumulator/Local` (`batchErr`).

## The main declarations
`KzgAcc.defect`, `check_iff_defect`, `defect_accumulate`, `defect_accumulate_two`,
`defect_collapse`, `check_trivial`, `eval_fromDualMsm`, `atMost_foldBad`,
`deferredCheck_sound`, `deferredCheck_two`, `deferredCheck_powers`, `accumulate_check_of_all`,
`DeferredCheckSound`.

## How to read it
Algebra first (defects), then counts (bad sets of `r`), then the statements on `check`.

## What it does not do
No random oracle and no algebraic model: the sponge that derives `r` is not ported, so `r` is
universally quantified and the bad set is a function of the inputs only.
-/

set_option autoImplicit false

namespace Midfall.Security.Accumulator

open Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## Shapes and the defect -/

/-- As many bases as scalars (Rust asserts it in `Msm::new`, msm.rs:88; `eval` zips). -/
def AccMsmWellSized (m : AccMsm (Fr p) G₁) : Prop := m.bases.size = m.scalars.size

/-- Both sides well sized. -/
def WellSized (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Prop :=
  AccMsmWellSized a.lhs ∧ AccMsmWellSized a.rhs

/-- Every fixed-base name of `a` is in `fb` (no "Base not provided" panic, msm.rs:153). -/
def NamesIn (fb : Array (String × G₁)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Prop :=
  ∀ e ∈ a.lhs.fixedBaseScalars.toList ++ a.rhs.fixedBaseScalars.toList,
    (fb.findIdx? (fun b => b.1 == e.1)).isSome = true

/-- **The pairing defect of an accumulator**: `pairingDefect` of its two evaluated sides. -/
def defect (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Additive Gₜ :=
  pairingDefect params (a.lhs.eval fb) (a.rhs.eval fb)

/-- **`check` accepts exactly when the defect is zero**, on accumulators that cannot panic.
    Proof: `kzgAcc_check_iff`, `AccMsm.evalChecked_of`, `rustPairingCheck_iff_defect`. -/
theorem check_iff_defect (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (hs : WellSized a) (hn : NamesIn fb a) :
    a.check params fb = .ok true ↔ defect params fb a = 0 := by
  sorry

/-- **A passing check has zero defect**, with no shape hypothesis.
    Proof: `kzgAcc_check_iff` (third conjunct), `rustPairingCheck_iff_defect`. -/
theorem defect_eq_zero_of_check (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (h : a.check params fb = .ok true) : defect params fb a = 0 := by
  -- Short: read the pairing equation out of `kzgAcc_check_iff`.
  exact (rustPairingCheck_iff_defect params _ _).1 ((kzgAcc_check_iff a params fb).1 h).2.2

/-! ## The weights and Lemma A (the defect of a fold) -/

/-- The weight of input `i` of `accumulate` (accumulator.rs:228-236): `1` for `i = 0`, else
    `r ^ i`, cut by `truncate` under `truncatedChallenges`. Each power is cut separately. -/
def foldWeight (F : Features) (numBits : ℕ) (r : Fr p) (i : ℕ) : Fr p :=
  if i = 0 then 1 else if F.truncatedChallenges then truncate numBits (r ^ i) else r ^ i

/-- `self + r · other` evaluates to `eval self · (r • eval other)` (msm.rs:163-181).
    Proof: `msmSpecific_eq_prod`, `List.zip_append` (sizes agree), induction on the fixed part
    with `accMapInsertAdd` adding `r * v` under its name. -/
theorem eval_accumulateWithR (m o : AccMsm (Fr p) G₁) (r : Fr p) (fb : Array (String × G₁))
    (hm : AccMsmWellSized m) (ho : AccMsmWellSized o) :
    (m.accumulateWithR o r).eval fb = m.eval fb * gsmul r (o.eval fb) := by
  sorry

/-- **Lemma A: the defect of a fold is the weighted sum of the defects.**
    Proof: `powers_eq` (`powers r n = (List.range n).map (r ^ ·)`), induction on the `foldl` of
    `accumulate` with `eval_accumulateWithR` on both sides, bilinearity of `P.e`. -/
theorem defect_accumulate (F : Features) (numBits : ℕ) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) (out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : ∀ a ∈ accs.toList, WellSized a)
    (h : KzgAcc.accumulate F numBits r accs = .ok out) :
    WellSized out ∧ ((∀ a ∈ accs.toList, NamesIn fb a) → NamesIn fb out) ∧
    defect params fb out =
      ∑ i : Fin accs.size, foldWeight F numBits r i • defect params fb accs[i] := by
  sorry

/-- Lemma A for two inputs, the only arity the repository folds with truncation.
    Proof: unfold `accumulate` on `#[a₀, a₁]`; `eval_accumulateWithR`; `pairingDefect_batched`. -/
theorem defect_accumulate_two (F : Features) (numBits : ℕ) (r : Fr p)
    (a₀ a₁ out : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (h₀ : WellSized a₀) (h₁ : WellSized a₁)
    (h : KzgAcc.accumulate F numBits r #[a₀, a₁] = .ok out) :
    defect params fb out = defect params fb a₀ + foldWeight F numBits r 1 • defect params fb a₁ := by
  sorry

/-- `collapse` keeps the defect (msm.rs:126-137). Proof: `msmSpecific_eq_prod`, `gsmul_one`. -/
theorem defect_collapse (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (hs : WellSized a) :
    defect params fb a.collapse = defect params fb a := by
  sorry

/-- **The trivial accumulator passes** whatever the bases (accumulator.rs:175-188): the
    non-vacuity anchor of T5. Proof: `accMsm_eval_single`, `gsmul_zero`, `map_one`-style
    pairing of the identity; names by induction on the `foldl` of `accMapInsert`. -/
theorem check_trivial (names : Array String) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁))
    (hn : ∀ n ∈ names.toList, (fb.findIdx? (fun b => b.1 == n)).isSome = true) :
    (KzgAcc.trivial (p := p) (G₂ := G₂) (Gₜ := Gₜ) names).check params fb = .ok true := by
  sorry

/-- The value of one side of a `DualMSM` (labels dropped): `∏ s_i · b_i`. -/
def sideValue (side : Array (CommitmentLabel × Fr p × G₁)) : G₁ :=
  (side.toList.map fun t => gsmul t.2.1 t.2.2).prod

/-- No verifying-key label (`fixed i`, `permutation i`, `custom "-G"`) occurs twice on a side
    (hazard H6: `from_dual_msm` overwrites, accumulator.rs:106,111,115). -/
def FixedLabelsDistinct (d : DualMSM (Fr p) G₁ G₂ Gₜ) : Prop :=
  let key : CommitmentLabel → Option String := fun l => match l with
    | .fixed i => some ("f" ++ toString i)
    | .permutation i => some ("p" ++ toString i)
    | .custom s => if s == "-G" then some "-G" else none
    | _ => none
  ((DualMSM.split d).1.toList.filterMap (fun t => key t.1)).Nodup ∧
    ((DualMSM.split d).2.toList.filterMap (fun t => key t.1)).Nodup

/-- **`from_dual_msm` keeps both values** when it does not panic and labels are distinct.
    Proof: induction on `processMsm`; each moved term is looked up by `sameFixedBase` to the
    same base; `hd` rules out an overwrite. -/
theorem eval_fromDualMsm (d : DualMSM (Fr p) G₁ G₂ Gₜ) (pre : String)
    (fb : Array (String × G₁)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (hd : FixedLabelsDistinct d)
    (h : KzgAcc.fromDualMsm d pre fb = .ok a) :
    WellSized a ∧ NamesIn fb a ∧ a.lhs.eval fb = sideValue (DualMSM.split d).1 ∧
      a.rhs.eval fb = sideValue (DualMSM.split d).2 := by
  sorry

/-! ## Lemma C: bad folding scalars, as counts -/

/-- The folding scalars that cancel a vector of defects `δ` with the fold's weights. -/
def foldBad (F : Features) (numBits : ℕ) {n : ℕ} (δ : Fin n → Additive Gₜ) : Set (Fr p) :=
  {r | ∑ i : Fin n, foldWeight F numBits r i • δ i = 0}

/-- **General count**: a non-zero vector of defects is cancelled by at most `batchErr` scalars.
    Hypothesis `hb`: `truncate numBits 1 = 1`, so weight 0 is the `batchWeights` weight
    (false only for `numBits = 0`). Proof: pick a dual functional `φ` with `φ (δ k) ≠ 0`
    (`Module.forall_dual_apply_eq_zero_iff`); `foldBad ⊆` the set of `ncard_le_batchErr` for
    `φ ∘ δ`. -/
theorem atMost_foldBad (F : Features) (fc : FieldConsts (Fr p)) {n : ℕ}
    (δ : Fin n → Additive Gₜ) (hδ : δ ≠ 0) (hb : truncate (p := p) fc.numBits 1 = 1) :
    AtMost (foldBad F fc.numBits δ) (batchErr F fc n) := by
  sorry

/-- The two-input bound: `⌈p / 2^k⌉` with truncation, `1` without. -/
def fold2Bound (p : ℕ) (F : Features) (numBits : ℕ) : ℕ :=
  if F.truncatedChallenges then (p + 2 ^ truncBits numBits - 1) / 2 ^ truncBits numBits else 1

/-- **Two inputs (C2 and CT)**: at most `fold2Bound` scalars cancel two defects not both zero.
    Proof: at most one weight `t` gives `δ₀ + t • δ₁ = 0` (`smul_eq_zero`, `sub_smul`); under
    truncation its preimage is a fibre (`truncate_fibre_atMost`, `AtMost.preimage`). -/
theorem atMost_foldBad_two (F : Features) (numBits : ℕ) (δ₀ δ₁ : Additive Gₜ)
    (h : δ₀ ≠ 0 ∨ δ₁ ≠ 0) :
    AtMost {r : Fr p | δ₀ + foldWeight F numBits r 1 • δ₁ = 0} (fold2Bound p F numBits) := by
  sorry

/-! ## T5 on the Reference's `accumulate` and `check` -/

/-- **T5, deferred-check soundness (general count).** If some input fails `check`, at most
    `batchErr F fc n` scalars `r` make the fold pass. The bad set depends on the inputs only.
    Hypotheses: `hs`, `hn`: no panic (else `check` rejects for another reason); `hb` as in
    `atMost_foldBad`. Does not say how `r` is drawn. Proof: `defect_accumulate`,
    `check_iff_defect`, `atMost_foldBad`. -/
theorem deferredCheck_sound (F : Features) (fc : FieldConsts (Fr p))
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hb : truncate (p := p) fc.numBits 1 = 1)
    (hfail : ¬ ∀ a ∈ accs.toList, a.check params fb = .ok true) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      out.check params fb = .ok true} (batchErr F fc accs.size) := by
  sorry

/-- **T5, two inputs**, both profiles: at most `fold2Bound` bad scalars (about `2^-128 · p`
    truncated, one untruncated). Proof: `defect_accumulate_two`, `atMost_foldBad_two`. -/
theorem deferredCheck_two (F : Features) (numBits : ℕ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (a₀ a₁ : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (h₀ : WellSized a₀) (h₁ : WellSized a₁) (n₀ : NamesIn fb a₀) (n₁ : NamesIn fb a₁)
    (hfail : ¬ (a₀.check params fb = .ok true ∧ a₁.check params fb = .ok true)) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F numBits r #[a₀, a₁] = .ok out ∧
      out.check params fb = .ok true} (fold2Bound p F numBits) := by
  sorry

/-- **T5, untruncated, any arity**: at most `n - 1` bad scalars.
    Proof: `deferredCheck_sound` and `batchErr_powers`. -/
theorem deferredCheck_powers (F : Features) (fc : FieldConsts (Fr p))
    (hF : F.truncatedChallenges = false) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hfail : ¬ ∀ a ∈ accs.toList, a.check params fb = .ok true) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      out.check params fb = .ok true} (accs.size - 1) := by
  sorry

/-- **Lemma B (completeness)**: if every input passes, the fold passes, for every `r`.
    Proof: `defect_accumulate` gives a sum of zeros; `check_iff_defect`. -/
theorem accumulate_check_of_all (F : Features) (numBits : ℕ) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) (out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hall : ∀ a ∈ accs.toList, a.check params fb = .ok true)
    (h : KzgAcc.accumulate F numBits r accs = .ok out) :
    out.check params fb = .ok true := by
  sorry

/-- **T5 as a proposition** (SPEC §7.5 `Statements.DeferredCheckSound`), for the assembly to
    reuse: the statement of `deferredCheck_sound` for every group, profile and input. -/
def DeferredCheckSound : Prop :=
  ∀ (F : Features) (fc : FieldConsts (Fr p)) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)),
    (∀ a ∈ accs.toList, WellSized a) → (∀ a ∈ accs.toList, NamesIn fb a) →
    truncate (p := p) fc.numBits 1 = 1 →
    ¬ (∀ a ∈ accs.toList, a.check params fb = .ok true) →
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      out.check params fb = .ok true} (batchErr F fc accs.size)

/-- T5 holds, from `deferredCheck_sound`. -/
theorem deferredCheckSound : DeferredCheckSound (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) :=
  -- Direct application.
  fun F fc params fb accs hs hn hb hf => deferredCheck_sound F fc params fb accs hs hn hb hf

end Midfall.Security.Accumulator
