import Midfall.Gen.Plan.Quotient.Gate
import Midfall.Ir.Blocks.Quotient.Layout
import Midfall.Proofs.Quotient.Affine
import Midfall.Reference.Exec.Accumulator

/-!
# Midfall.Proofs.Quotient.Lower: a lowered gate has the value the Reference verifier gives the gate

## Purpose
The correctness of the first compiler pass, the lowering (`lowerN`, and the bytecode compiler's
form of it, `lower`; both in `Midfall/Gen/Plan/Quotient/Gate.lean`). The Reference verifier
evaluates a gate over arrays of evaluations, indexed by query number; the lowered gate reads words
of memory. `EvalWords` says that the two agree, query by query; it is the hypothesis the earlier
blocks of the contract establish. Layer: algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `InData`, `HoldsAt`: an address of a word of the data region; the word there is a scalar's
  canonical representative.
* `EvalWords`: the memory holds the evaluations and the challenges the Reference verifier uses.
* `memVal`, `Readable`: the value of a memory operand, and that it is a canonical word in the data
  region.

## Main statements
* `lower_eq_ok`: `lower` succeeds exactly where `lowerN` does, with `lowerN`'s expression, its
  columns forgotten.
* `lower_eqns`: `lower` satisfies the equations of the recursion it replaced, case by case.
* `queryN_spec`: a query that is lowered has the word that `evalWord` gives, or is a selector.
* `lowerN_correct`: when `lowerN` succeeds, the Reference verifier's evaluator succeeds on the gate
  with the value of the lowered expression, and every operand is readable.
* `lower_correct`: the same, read through `lower`.

## Proof strategy
Induction on the gate, along `lowerN`. A query is the test `isQuery` and one field of `EvalWords`;
the other cases combine the two hypotheses of the operands. `lower` is `lowerN` followed by a map,
so its theorem is a corollary.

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
/-- **`lower` succeeds exactly where `lowerN` does**, with the expression that `lowerN` gives, its
    columns forgotten. -/
theorem lower_eq_ok {cs : ConstraintSystem (Fr p)} {L : QLayout} {e : Expression (Fr p)}
    {t : QExpr (Fr p)} : lower cs L e = .ok t ↔ ∃ n, lowerN cs L e = .ok n ∧ n.toQ p = t := by
  unfold lower
  cases lowerN cs L e <;> simp [Except.map]

omit [Fact (Nat.Prime p)] in
/-- Where `lowerN` succeeds, `lower` gives its expression with the columns forgotten. -/
theorem lower_of_lowerN {cs : ConstraintSystem (Fr p)} {L : QLayout} {e : Expression (Fr p)}
    {n : NExpr} (h : lowerN cs L e = .ok n) : lower cs L e = .ok (n.toQ p) :=
  lower_eq_ok.2 ⟨n, h, rfl⟩

/-- **`lower` is the lowering it replaced.** Before it was `lowerN` with the columns forgotten, the
    bytecode compiler's lowering was a recursion of its own, with these equations (Rust
    `quotient_expr_from_expression` with the closures of `DataQuotientExpressionEnv`,
    `vm/mod.rs:2338-2420`). `lower` satisfies every one of them, so the programs of the generator
    are the same.

    In words: a constant is itself; a virtual selector is refused; a query whose index is not the
    key's is refused; a fixed query of a simple selector's column is the constant 1, any other query
    the word at the address the layout gives for its column and rotation, and the error
    `missingEval` without one; a query of a public (not committed) instance column is token 9
    (`INSTANCE_EVAL_MPTR`); a challenge is the word at its address; a negation, a sum and a product
    lower their operands from left to right, and `scaled a c` is the product of `a` and the
    constant `c`, in this order. -/
theorem lower_eqns (cs : ConstraintSystem (Fr p)) (L : QLayout) :
    (∀ c, lower cs L (.constant c) = .ok (.const c)) ∧
    (∀ s, lower cs L (.selector s) = .error .virtualSelector) ∧
    (∀ q, lower cs L (.fixed q) =
      if isQuery cs.fixedQueries q.index q.columnIndex q.rotation then
        if cs.hasSimpleSelectorCol q.columnIndex then .ok (.const 1)
        else match L.fixed q.columnIndex q.rotation.int with
          | some a => .ok (.mem (.lit a))
          | none => .error (.missingEval q.columnIndex q.rotation.int)
      else .error (.queryIndex q.columnIndex q.rotation.int)) ∧
    (∀ q, lower cs L (.advice q) =
      if isQuery cs.adviceQueries q.index q.columnIndex q.rotation then
        match L.advice q.columnIndex q.rotation.int with
          | some a => .ok (.mem (.lit a))
          | none => .error (.missingEval q.columnIndex q.rotation.int)
      else .error (.queryIndex q.columnIndex q.rotation.int)) ∧
    (∀ q, lower cs L (.instance q) =
      if isQuery cs.instanceQueries q.index q.columnIndex q.rotation then
        if q.columnIndex < L.numCommitted then
          match L.committed q.columnIndex q.rotation.int with
            | some a => .ok (.mem (.lit a))
            | none => .error (.missingEval q.columnIndex q.rotation.int)
        else .ok (.mem (.token instanceEvalToken))
      else .error (.queryIndex q.columnIndex q.rotation.int)) ∧
    (∀ c, lower cs L (.challenge c) = match L.challenge c.index with
      | some a => .ok (.mem (.lit a))
      | none => .error (.missingChallenge c.index)) ∧
    (∀ a, lower cs L (.negated a) = do
      let x ← lower cs L a
      .ok (.neg x)) ∧
    (∀ a b, lower cs L (.sum a b) = do
      let x ← lower cs L a
      let y ← lower cs L b
      .ok (.add x y)) ∧
    (∀ a b, lower cs L (.product a b) = do
      let x ← lower cs L a
      let y ← lower cs L b
      .ok (.mul x y)) ∧
    (∀ a c, lower cs L (.scaled a c) = do
      let x ← lower cs L a
      .ok (.mul x (.const c))) := by
  -- Strategy: unfold `lower` and `lowerN`; a query is a case split on the tests and the address,
  -- an operation one on the result of each operand.
  refine ⟨fun c => ?_, fun s => rfl, fun q => ?_, fun q => ?_, fun q => ?_, fun c => ?_,
    fun a => ?_, fun a b => ?_, fun a b => ?_, fun a c => ?_⟩
  · simp [lower, lowerN, Except.map, NExpr.toQ]
  · simp only [lower, lowerN, queryN, evalWord]
    split
    · split
      · rfl
      · cases L.fixed q.columnIndex q.rotation.int <;> rfl
    · rfl
  · simp only [lower, lowerN, queryN, evalWord]
    split
    · cases L.advice q.columnIndex q.rotation.int <;> rfl
    · rfl
  · simp only [lower, lowerN, queryN, evalWord]
    split
    · split
      · cases L.committed q.columnIndex q.rotation.int <;> rfl
      · rfl
    · rfl
  · simp only [lower, lowerN, queryN, evalWord]
    cases L.challenge c.index <;> rfl
  all_goals
    simp only [lower, lowerN]
    cases lowerN cs L a <;> (try cases lowerN cs L b) <;>
      simp [Except.map, bind, Except.bind, NExpr.toQ]

omit [Fact (Nat.Prime p)] in
/-- **One query**: it is lowered only if its index is the key's (`ok`), to the constant 1 of a
    simple selector or to a word that the layout has. -/
theorem queryN_spec {cs : ConstraintSystem (Fr p)} {L : QLayout} {ok : Bool} {k : ColKind}
    {c : Nat} {rot : Int} {n : NExpr} (h : queryN cs L ok k c rot = .ok n) : ok = true ∧
      ((evalWord cs L k c rot = .ok none ∧ n = .selector c) ∨
        ∃ w, evalWord cs L k c rot = .ok (some w) ∧ n = .col k c rot w) := by
  unfold queryN at h
  split at h
  · next hk =>
      refine ⟨hk, ?_⟩
      cases he : evalWord cs L k c rot with
      | error e => rw [he] at h; cases h
      | ok w =>
          rw [he] at h
          cases w with
          | none => cases h; exact .inl ⟨rfl, rfl⟩
          | some w => cases h; exact .inr ⟨w, rfl, rfl⟩
  · cases h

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

    In words: when `lowerN` turns the gate expression `e` into `n`, and the memory holds the
    Reference verifier's evaluations, then that verifier's evaluator does not fail on `e` and
    returns the value of `n` with its columns forgotten (`NExpr.toQ`, the expression that the
    bytecode compiler gets); and every memory operand of that expression is a canonical word of the
    data region.

    Hypotheses: `hp`: a scalar fits a word, so a canonical word gives the scalar back. `hE`: see
    `EvalWords`.

    What it does not say: which gates `lowerN` accepts (all without virtual selectors, when the
    layout is complete).

    Used by `lower_correct` and `lines_correct`. -/
theorem lowerN_correct (hp : p < 2 ^ 256) (hE : EvalWords cfg len cs L ae fe ie ch dat) :
    ∀ {e : Expression (Fr p)} {n : NExpr}, lowerN cs L e = .ok n →
      Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e =
        .ok ((n.toQ p).den (memVal cfg len L dat)) ∧
      (n.toQ p).AllMem (Readable p cfg len L dat) := by
  -- Strategy: induction on the gate; a query is `queryN_spec`, `isQuery_spec` and one field of
  -- `hE`; a constant is its own number's scalar.
  intro e
  induction e with
  | constant c =>
      intro n h
      cases h
      exact ⟨by simp only [NExpr.toQ, QExpr.den, ZMod.natCast_zmod_val]; rfl, trivial⟩
  | selector s => intro n h; cases h
  | fixed q =>
      intro n h
      obtain ⟨hq, h⟩ := queryN_spec h
      obtain ⟨i, k, hi, hk, h1, h2⟩ := isQuery_spec hq
      rw [← h1, ← h2] at h
      simp only [Expression.evaluate, Expression.verifierCallbacks, hi, queryEvalsAt]
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩
      · split at hw
        · next hs => exact ⟨by simp [hE.simple i k hk hs, NExpr.toQ, QExpr.den], trivial⟩
        · split at hw <;> cases hw
      · split at hw
        · cases hw
        · next hs =>
            split at hw <;> cases hw
            next a ha =>
            obtain ⟨v, hv, hw⟩ := hE.fixed i k a hk (by simpa using hs) ha
            obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
            exact ⟨by simp [hv, NExpr.toQ, EvalWord.toQ, QExpr.den, e1], e2⟩
  | advice q =>
      intro n h
      obtain ⟨hq, h⟩ := queryN_spec h
      obtain ⟨i, k, hi, hk, h1, h2⟩ := isQuery_spec hq
      rw [← h1, ← h2] at h
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> split at hw <;> cases hw
      next a ha =>
      obtain ⟨v, hv, hw⟩ := hE.advice i k a hk ha
      obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
      exact ⟨by simp [Expression.evaluate, Expression.verifierCallbacks, hi, queryEvalsAt, hv,
        NExpr.toQ, EvalWord.toQ, QExpr.den, e1], e2⟩
  | «instance» q =>
      intro n h
      obtain ⟨hq, h⟩ := queryN_spec h
      obtain ⟨i, k, hi, hk, h1, h2⟩ := isQuery_spec hq
      rw [← h1, ← h2] at h
      simp only [Expression.evaluate, Expression.verifierCallbacks, hi, queryEvalsAt]
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩
      · split at hw
        · split at hw <;> cases hw
        · cases hw
      · split at hw
        · next hs =>
            split at hw <;> cases hw
            next a ha =>
            obtain ⟨v, hv, hw⟩ := hE.committed i k a hk hs ha
            obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
            exact ⟨by simp [hv, NExpr.toQ, EvalWord.toQ, QExpr.den, e1], e2⟩
        · next hs =>
            cases hw
            obtain ⟨v, hv, hw⟩ := hE.publicInput i k hk hs
            obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .token instanceEvalToken) hp hw
            exact ⟨by simp [hv, NExpr.toQ, EvalWord.toQ, QExpr.den, e1], e2⟩
  | challenge c =>
      intro n h
      obtain ⟨-, h⟩ := queryN_spec h
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> split at hw <;> cases hw
      next a ha =>
      obtain ⟨v, hv, hw⟩ := hE.challenge c.index a ha
      obtain ⟨e1, e2⟩ := HoldsAt.memVal (L := L) (m := .lit a) hp hw
      exact ⟨by simp [Expression.evaluate, Expression.verifierCallbacks, hv, NExpr.toQ,
        EvalWord.toQ, QExpr.den, e1], e2⟩
  | negated a iha =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      exact ⟨by simp only [Expression.evaluate, ea]; rfl, ma⟩
  | sum a b iha ihb =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      obtain ⟨eb, mb⟩ := ihb hz
      exact ⟨by simp only [Expression.evaluate, ea, eb]; rfl, ma, mb⟩
  | product a b iha ihb =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨z, hz, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      obtain ⟨eb, mb⟩ := ihb hz
      exact ⟨by simp only [Expression.evaluate, ea, eb]; rfl, ma, mb⟩
  | scaled a c iha =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      obtain ⟨ea, ma⟩ := iha hx
      have hc : ((c.val : ℕ) : Fr p) = c := ZMod.natCast_zmod_val c
      exact ⟨by simp only [Expression.evaluate, ea, NExpr.toQ, QExpr.den, hc]; rfl, ma, trivial⟩

/-- **The bytecode compiler's lowering is correct**: `lowerN_correct`, read through `lower`.

    In words: when `lower` turns the gate expression `e` into `t`, and the memory holds the
    Reference verifier's evaluations, then that verifier's evaluator does not fail on `e` and
    returns the value of `t`; and every memory operand of `t` is a canonical word of the data
    region.

    Used by `gateIds_ref` and `compile_correct`. -/
theorem lower_correct (hp : p < 2 ^ 256) (hE : EvalWords cfg len cs L ae fe ie ch dat) :
    ∀ {e : Expression (Fr p)} {t : QExpr (Fr p)}, lower cs L e = .ok t →
      Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e =
        .ok (t.den (memVal cfg len L dat)) ∧ t.AllMem (Readable p cfg len L dat) := by
  intro e t h
  obtain ⟨n, hn, rfl⟩ := lower_eq_ok.1 h
  exact lowerN_correct hp hE hn

end

end Midfall.Proofs.Quotient
