import Midfall.Ir.Blocks.Quotient.Layout
import Midfall.Proofs.Quotient.Affine
import Midfall.Reference.Exec.Accumulator

/-!
# Midfall.Proofs.Quotient.Lower: a lowered gate has the value the Reference verifier gives the gate

## Purpose
The correctness of the first compiler pass (`lower`, `Midfall/Gen/Plan/Quotient/Expr.lean`). The
Reference verifier evaluates a gate over arrays of evaluations, indexed by query number; the
compiled gate reads words of memory. `EvalWords` says that the two agree, query by query; it is
the hypothesis the earlier blocks of the contract establish. Layer: algebra (SPEC §3), for the
compiler (§7.4).

## Main definitions
* `InData`, `HoldsAt`: an address of a word of the data region; the word there is a scalar's
  canonical representative.
* `EvalWords`: the memory holds the evaluations and the challenges the Reference verifier uses.
* `memVal`, `Readable`: the value of a memory operand, and that it is a canonical word in the data
  region.

## Main statements
* `lower_correct`: when `lower` succeeds, the Reference verifier's evaluator succeeds on the gate
  with the value of the lowered expression, and every operand is readable.

## Proof strategy
Induction on the gate. A query is the test `isQuery` and one field of `EvalWords`; the other cases
combine the two hypotheses of the operands.

## Assumptions
None beyond the hypotheses of the theorem.

## References
SPEC §7.4; `Midfall/Reference/Exec/Circuit.lean` (`Expression.evaluate`,
`Expression.verifierCallbacks`); `Midfall/Reference/Exec/Verifier.lean` (`readFixedEvals`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **`q` is the address of a word of the data region**: the part of `QCfg.dptr` that is about the
    layout. (The rest, `q < 65536`, follows from the program: an instruction with a larger address
    is refused.) -/
structure InData (cfg : QCfg) (len q : Nat) : Prop where
  /-- At or after the region's start. -/
  low : cfg.dataAddr len ≤ q
  /-- At a word boundary of the region. -/
  aligned : (q - cfg.dataAddr len) % 32 = 0
  /-- Before the region's end. -/
  high : (q - cfg.dataAddr len) / 32 < cfg.ndata

/-- An address in the data region passes the interpreter's pointer test, once it is below `2^16`. -/
theorem InData.dptr {cfg : QCfg} {len q : Nat} (h : InData cfg len q) (hq : q ≤ 65535) :
    cfg.dptr len q = true := by
  simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨by omega, h.low⟩, h.aligned⟩, h.high⟩

/-- **The word at address `q` of the data region is the scalar `v`**, written as its canonical
    representative. `dat` is the data region, word by word. -/
structure HoldsAt (cfg : QCfg) (len : Nat) (dat : Nat → U256) (q : Nat) (v : Fr p) : Prop where
  /-- The address is in the data region. -/
  inData : InData cfg len q
  /-- The word there. -/
  word : dat (dIdx cfg len q) = frWord v

/-- **The memory holds what the Reference verifier evaluates gates with.** `ae`, `fe`, `ie`, `ch`
    are its evaluations of the advice, fixed and instance queries, by query number, and its
    challenges; `dat` is the data region when the interpreter starts.

    Where each field comes from in the contract:
    * `advice`, `fixed`, `committed`: the transcript block reads each evaluation from the calldata,
      rejects it unless it is below `r`, and stores it at the address the layout gave it. The
      layout gives one address per (column, rotation), so this needs the key's query list to have
      no repetition, which `query_advice_index` and its siblings ensure when the circuit is built.
    * `simple`: a fact about the Reference verifier alone, proved for every transcript
      (`readFixedEvals_simple`, `Midfall/Proofs/Quotient/Selector.lean`).
    * `publicInput`: the Lagrange block computes this evaluation. There is one public column, at
      rotation 0; the generator refuses other keys.
    * `challenge`: the transcript block squeezes it. -/
structure EvalWords (cfg : QCfg) (len : Nat) (cs : ConstraintSystem (Fr p)) (L : QLayout)
    (ae fe ie ch : Array (Fr p)) (dat : Nat → U256) : Prop where
  /-- Advice query `i`: its evaluation is at the address of its column and rotation. -/
  advice : ∀ (i : Nat) (q : Column × Rotation) (a : Nat), cs.adviceQueries[i]? = some q →
    L.advice q.1.index q.2.int = some a → ∃ v, ae[i]? = some v ∧ HoldsAt cfg len dat a v
  /-- Fixed query `i`, not of a simple selector: likewise. -/
  fixed : ∀ (i : Nat) (q : Column × Rotation) (a : Nat), cs.fixedQueries[i]? = some q →
    cs.hasSimpleSelectorCol q.1.index = false → L.fixed q.1.index q.2.int = some a →
    ∃ v, fe[i]? = some v ∧ HoldsAt cfg len dat a v
  /-- Fixed query `i` of a simple selector: the Reference verifier's evaluation is 1. -/
  simple : ∀ (i : Nat) (q : Column × Rotation), cs.fixedQueries[i]? = some q →
    cs.hasSimpleSelectorCol q.1.index = true → fe[i]? = some 1
  /-- Instance query `i` of a committed column: its evaluation is at its address. -/
  committed : ∀ (i : Nat) (q : Column × Rotation) (a : Nat), cs.instanceQueries[i]? = some q →
    q.1.index < L.numCommitted → L.committed q.1.index q.2.int = some a →
    ∃ v, ie[i]? = some v ∧ HoldsAt cfg len dat a v
  /-- Instance query `i` of a public column: its evaluation is at `INSTANCE_EVAL_MPTR`. -/
  publicInput : ∀ (i : Nat) (q : Column × Rotation), cs.instanceQueries[i]? = some q →
    ¬ q.1.index < L.numCommitted →
    ∃ v, ie[i]? = some v ∧ HoldsAt cfg len dat (L.token instanceEvalToken) v
  /-- Challenge `i`: at its address. -/
  challenge : ∀ (i a : Nat), L.challenge i = some a →
    ∃ v, ch[i]? = some v ∧ HoldsAt cfg len dat a v

/-- The address of a memory operand. -/
def memAddr (L : QLayout) : QMem → Nat
  | .lit q => q
  | .token t => L.token t

/-- The value of a memory operand: the number its word holds, as a scalar. -/
def memVal (cfg : QCfg) (len : Nat) (L : QLayout) (dat : Nat → U256) (m : QMem) : Fr p :=
  ((dat (dIdx cfg len (memAddr L m))).toNat : Fr p)

/-- **The operand can be read**: its address is in the data region and its word is canonical. -/
def Readable (p : ℕ) [Fact (Nat.Prime p)] (cfg : QCfg) (len : Nat) (L : QLayout)
    (dat : Nat → U256) (m : QMem) : Prop :=
  HoldsAt cfg len dat (memAddr L m) (memVal (p := p) cfg len L dat m)

/-- `isQuery` gives the key's query at the index. -/
theorem isQuery_spec {qs : Array (Column × Rotation)} {idx : Option Nat} {col : Nat}
    {rot : Rotation} (h : isQuery qs idx col rot = true) :
    ∃ i q, idx = some i ∧ qs[i]? = some q ∧ q.1.index = col ∧ q.2.int = rot.int := by
  unfold isQuery at h
  split at h
  · cases h
  · next i =>
    split at h
    · next q hq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨i, q, rfl, hq, h.1, h.2⟩
    · cases h

omit [Fact (Nat.Prime p)] in
/-- `memAt` succeeds only on an address the layout gives. -/
theorem memAt_spec {e : QError} {a : Option Nat} {t : QExpr (Fr p)}
    (h : memAt e a = .ok t) :
    ∃ q, a = some q ∧ t = .mem (.lit q) := by
  cases a with
  | none => cases h
  | some q => cases h; exact ⟨q, rfl, rfl⟩

section
variable {cfg : QCfg} {len : Nat} {cs : ConstraintSystem (Fr p)} {L : QLayout}
  {ae fe ie ch : Array (Fr p)} {dat : Nat → U256}

/-- A word that holds the scalar `v` has the value `v`, and is readable. -/
theorem HoldsAt.memVal (hp : p < 2 ^ 256) {m : QMem} {v : Fr p}
    (h : HoldsAt cfg len dat (memAddr L m) v) :
    memVal cfg len L dat m = v ∧ Readable p cfg len L dat m := by
  have e : Quotient.memVal cfg len L dat m = v := by
    rw [Quotient.memVal, h.word, natCast_frWord_toNat hp]
  exact ⟨e, by rw [Readable, e]; exact h⟩

/-- **The lowering is correct.**

    In words: when `lower` turns the gate expression `e` into `t`, and the memory holds the
    Reference verifier's evaluations, then that verifier's evaluator does not fail on `e` and
    returns the value of `t`; and every memory operand of `t` is a canonical word of the data
    region.

    Hypotheses: `hp`: a scalar fits a word, so a canonical word gives the scalar back. `hE`: see
    `EvalWords`.

    What it does not say: which gates `lower` accepts (all without virtual selectors, when the
    layout is complete).

    Used by `gateIds_ref` and `compile_correct`. -/
theorem lower_correct (hp : p < 2 ^ 256) (hE : EvalWords cfg len cs L ae fe ie ch dat) :
    ∀ {e : Expression (Fr p)} {t : QExpr (Fr p)}, lower cs L e = .ok t →
      Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e =
        .ok (t.den (memVal cfg len L dat)) ∧ t.AllMem (Readable p cfg len L dat) := by
  -- Strategy: induction on the gate; a query is `isQuery_spec` and one field of `hE`.
  intro e
  induction e with
  | constant c =>
      intro t h
      cases h
      exact ⟨rfl, trivial⟩
  | selector s => intro t h; cases h
  | fixed q =>
      intro t h
      simp only [lower] at h
      split at h <;> [skip; cases h]
      next hq =>
      obtain ⟨i, k, hi, hk, h1, h2⟩ := isQuery_spec hq
      rw [← h1, ← h2] at h
      simp only [Expression.evaluate, Expression.verifierCallbacks, hi, queryEvalsAt]
      split at h
      · next hs =>
        cases h
        exact ⟨by simp [hE.simple i k hk hs, QExpr.den], trivial⟩
      · next hs =>
        obtain ⟨a, ha, rfl⟩ := memAt_spec h
        obtain ⟨v, hv, hw⟩ := hE.fixed i k a hk (by simpa using hs) ha
        obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
        exact ⟨by simp [hv, QExpr.den, e1], e2⟩
  | advice q =>
      intro t h
      simp only [lower] at h
      split at h <;> [skip; cases h]
      next hq =>
      obtain ⟨i, k, hi, hk, h1, h2⟩ := isQuery_spec hq
      rw [← h1, ← h2] at h
      obtain ⟨a, ha, rfl⟩ := memAt_spec h
      obtain ⟨v, hv, hw⟩ := hE.advice i k a hk ha
      obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
      exact ⟨by simp [Expression.evaluate, Expression.verifierCallbacks, hi, queryEvalsAt, hv,
        QExpr.den, e1], e2⟩
  | «instance» q =>
      intro t h
      simp only [lower] at h
      split at h <;> [skip; cases h]
      next hq =>
      obtain ⟨i, k, hi, hk, h1, h2⟩ := isQuery_spec hq
      rw [← h1, ← h2] at h
      simp only [Expression.evaluate, Expression.verifierCallbacks, hi, queryEvalsAt]
      split at h
      · next hs =>
        obtain ⟨a, ha, rfl⟩ := memAt_spec h
        obtain ⟨v, hv, hw⟩ := hE.committed i k a hk hs ha
        obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
        exact ⟨by simp [hv, QExpr.den, e1], e2⟩
      · next hs =>
        cases h
        obtain ⟨v, hv, hw⟩ := hE.publicInput i k hk hs
        obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .token instanceEvalToken) hp hw
        exact ⟨by simp [hv, QExpr.den, e1], e2⟩
  | challenge c =>
      intro t h
      obtain ⟨a, ha, rfl⟩ := memAt_spec h
      obtain ⟨v, hv, hw⟩ := hE.challenge c.index a ha
      obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
      exact ⟨by simp [Expression.evaluate, Expression.verifierCallbacks, hv, QExpr.den, e1], e2⟩
  | negated a iha =>
      intro t h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      exact ⟨by simp only [Expression.evaluate, ea]; rfl, ma⟩
  | sum a b iha ihb =>
      intro t h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      obtain ⟨eb, mb⟩ := ihb hz
      exact ⟨by simp only [Expression.evaluate, ea, eb]; rfl, ma, mb⟩
  | product a b iha ihb =>
      intro t h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      obtain ⟨eb, mb⟩ := ihb hz
      exact ⟨by simp only [Expression.evaluate, ea, eb]; rfl, ma, mb⟩
  | scaled a c iha =>
      intro t h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      exact ⟨by simp only [Expression.evaluate, ea]; rfl, ma, trivial⟩

end

end Midfall.Proofs.Quotient
