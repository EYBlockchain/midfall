import Midfall.Proofs.Quotient.Lower
import Midfall.Proofs.Quotient.Values
import Midfall.Proofs.Quotient.Fusion

/-!
# Midfall.Proofs.Quotient.Lines: the lines of a gate have the value the Reference verifier gives it

## Purpose
The correctness of the gates that the contract computes as Yul: the first gates of the circuit and
the native ones. It is for the emitter what `compile_correct` is for the interpreter's code. Layer:
algebra (SPEC §3), for the generator (§7.4).

## Main definitions
* `NExpr.toQ`: the expression of the bytecode compiler with the same words.
* `EvalName`: the name `x` stands for the word `w` of some column's evaluation.

## Main statements
* `colVar_inj`: two columns' variables have different names.
* `lowerN_lower`: `lowerN` succeeds only where `lower` does, with the same expression.
* `lines_correct`: **the lines of a gate give its result the word of the value of the Reference
  verifier's evaluator**, the fusion of seven-limb chains included.
* `gateIdent_sem`: **the printed block of the gate stores that word.**

## Proof strategy
`lowerN` is `lower` with the columns' names kept, so `lower_correct` gives the Reference verifier's
value and says that every word read is canonical. `eval_comp` turns it into the word of the
emitter's tree and `emit_spec` into the value of the last name; `fuseLimb7_solves` and the test
`boundIdent` keep it through the fusion. The names of the columns cannot be confused:
the first letter gives the kind, the digits up to the next `_` the column, the rest the rotation.

## Assumptions
None beyond the hypotheses of the theorems.

## Not covered
The folds of the values; the bodies of the permutation and of the lookups, whose expressions are
computed by the same emitter (`compress_spec` is ready for them); that every gate of a supported key
is accepted.

## References
SPEC §7.4; `docs/trials.md` T1; `Midfall/Proofs/Quotient/Correct.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Halo2 Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Algebra

/-! ### The names of the columns -/

/-- What follows the column's number in its name: nothing, or `_prev_` or `_next_` and a number. -/
def rotTail (rot : Int) : List Char :=
  if rot = 0 then []
  else if rot < 0 then "_prev_".toList ++ Nat.toDigits 10 rot.natAbs
  else "_next_".toList ++ Nat.toDigits 10 rot.natAbs

/-- The characters of a column's name. -/
theorem qCol_toList (s : String) (c : Nat) (rot : Int) :
    (qCol s c rot).toList = s.toList ++ '_' :: (Nat.toDigits 10 c ++ rotTail rot) := by
  unfold qCol rotTail
  split
  · simp
  · split <;> simp

/-- Decimal numerals are injective. -/
theorem toDigits_inj {i j : Nat} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  rw [← Midfall.Ir.toList_toString, ← Midfall.Ir.toList_toString] at h
  exact Nat.repr_inj.mp (String.toList_injective h)

/-- The tail gives the rotation. -/
theorem rotTail_inj {a b : Int} (h : rotTail a = rotTail b) : a = b := by
  have key : ∀ {i j : Int}, Nat.toDigits 10 i.natAbs = Nat.toDigits 10 j.natAbs →
      i.natAbs = j.natAbs := toDigits_inj
  unfold rotTail at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> simp at h <;>
    first | omega | (have := key h; omega)

/-- The digits of a name end where the tail starts. -/
theorem digits_split {i j : Nat} {a b : Int}
    (h : Nat.toDigits 10 i ++ rotTail a = Nat.toDigits 10 j ++ rotTail b) : i = j ∧ a = b := by
  have hd : ∀ (n : Nat), ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun n c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have ht : ∀ r : Int, (rotTail r).takeWhile Char.isDigit = [] := fun r => by
    unfold rotTail; split
    · rfl
    · split <;> rfl
  have h1 := congrArg (List.takeWhile Char.isDigit) h
  rw [List.takeWhile_append_of_pos (hd i), List.takeWhile_append_of_pos (hd j), ht, ht,
    List.append_nil, List.append_nil] at h1
  have := toDigits_inj h1
  subst this
  exact ⟨rfl, rotTail_inj (List.append_cancel_left h)⟩

/-- The letter of a kind of columns. -/
def kindChar : ColKind → Char
  | .advice => 'a' | .fixed => 'f' | .instance => 'i' | .challenge => 'c'

/-- The rotation a name shows; a challenge has none. -/
def shownRot : ColKind → Int → Int
  | .challenge, _ => 0
  | _, rot => rot

/-- The characters of a query's variable. -/
theorem colVar_toList (k : ColKind) (i : Nat) (rot : Int) : (colVar k i rot).toList =
    kindChar k :: '_' :: (Nat.toDigits 10 i ++ rotTail (shownRot k rot)) := by
  cases k <;> simp [colVar, qCol_toList, kindChar, shownRot]

/-- **Two columns' variables have different names**: the name determines the kind, the column and
    the rotation shown. -/
theorem colVar_inj {k k' : ColKind} {i i' : Nat} {rot rot' : Int}
    (h : colVar k i rot = colVar k' i' rot') :
    k = k' ∧ i = i' ∧ shownRot k rot = shownRot k' rot' := by
  have h := congrArg String.toList h
  rw [colVar_toList, colVar_toList] at h
  simp only [List.cons.injEq, true_and] at h
  refine ⟨?_, digits_split h.2⟩
  revert h; cases k <;> cases k' <;> simp [kindChar]

/-- A column's variable is no `varN`. -/
theorem colVar_ne_qVar (k : ColKind) (i : Nat) (rot : Int) (n : Nat) : colVar k i rot ≠ qVar n := by
  intro h
  have h := congrArg String.toList h
  rw [colVar_toList, qVar, idxName, String.toList_append] at h
  cases k <;> simp [kindChar] at h

/-! ### The words of a gate -/

variable {p : ℕ} [Fact (Nat.Prime p)] {cs : ConstraintSystem (Fr p)} {L : QLayout}

/-- **The name `x` stands for the word `w`**: some column's evaluation has that name and that
    word. -/
def EvalName (cs : ConstraintSystem (Fr p)) (L : QLayout) (x : String) (w : EvalWord) : Prop :=
  ∃ k i rot, x = colVar k i rot ∧ evalWord cs L k i rot = .ok (some w)

omit [Fact (Nat.Prime p)] in
/-- A challenge's word does not depend on the rotation. -/
theorem evalWord_shown (k : ColKind) (i : Nat) (rot : Int) :
    evalWord cs L k i rot = evalWord cs L k i (shownRot k rot) := by
  cases k <;> rfl

omit [Fact (Nat.Prime p)] in
/-- **The names of the evaluations cannot be confused**, with nothing bound outside. -/
theorem evalNaming : Naming (EvalName cs L) [] where
  one := by
    rintro x w w' ⟨k, i, rot, rfl, h⟩ ⟨k', i', rot', e, h'⟩
    obtain ⟨rfl, rfl, hr⟩ := colVar_inj e
    rw [evalWord_shown, hr, ← evalWord_shown, h'] at h
    simpa using h.symm
  var := by rintro x w ⟨k, i, rot, rfl, _⟩ n; exact colVar_ne_qVar k i rot n
  out := by simp
  outVar := by simp

/-- A word as an operand of the bytecode compiler: `INSTANCE_EVAL_MPTR` is a token there. -/
def _root_.Midfall.Ir.Qvm.EvalWord.toQ : EvalWord → QMem
  | .at a => .lit a
  | .sym _ _ => .token instanceEvalToken

/-- **The expression of the bytecode compiler with the same words** (`lower`). -/
def _root_.Midfall.Ir.Qvm.NExpr.toQ (p : ℕ) : NExpr → QExpr (Fr p)
  | .const c => .const c
  | .selector _ => .const 1
  | .col _ _ _ w => .mem w.toQ
  | .neg a => .neg (a.toQ p)
  | .sum a b => .add (a.toQ p) (b.toQ p)
  | .prod a b => .mul (a.toQ p) (b.toQ p)
  | .scaled a c => .mul (a.toQ p) (.const c)

/-- What `lowerN` gives for a query: the column's own word, at the address the bytecode compiler
    reads. -/
def Named (cs : ConstraintSystem (Fr p)) (L : QLayout) (k : ColKind) (i : Nat) (rot : Int)
    (w : EvalWord) : Prop :=
  evalWord cs L k i rot = .ok (some w) ∧ memAddr L w.toQ = w.addr

omit [Fact (Nat.Prime p)] in
/-- One query: `lowerN` gives a word that the layout has, or the constant 1. -/
theorem queryN_spec {ok : Bool} {k : ColKind} {c : Nat} {rot : Int} {n : NExpr}
    (h : queryN cs L ok k c rot = .ok n) : ok = true ∧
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

/-- **`lowerN` is `lower` with the columns kept**: where it succeeds, `lower` gives the same
    expression; every query has its column's word; and every constant is below `r`. -/
theorem lowerN_lower (hp : p = frMod) : ∀ {e : Expression (Fr p)} {n : NExpr},
    lowerN cs L e = .ok n → lower cs L e = .ok (n.toQ p) ∧ n.All (Named cs L) := by
  have hc : ∀ c : Fr p, c.val < frMod := fun c => by rw [← hp]; exact ZMod.val_lt c
  intro e
  induction e with
  | constant c =>
      intro n h; cases h
      exact ⟨by simp [lower, NExpr.toQ], hc c⟩
  | selector s => intro n h; cases h
  | fixed q =>
      intro n h
      obtain ⟨hq, h⟩ := queryN_spec h
      simp only [lower, hq, ite_true]
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩
      · split at hw
        · next hs => simp [hs, NExpr.toQ, NExpr.All]
        · split at hw <;> cases hw
      · split at hw
        · cases hw
        · next hs =>
            split at hw <;> cases hw
            next a ha =>
            exact ⟨by simp [hs, ha, memAt, NExpr.toQ, EvalWord.toQ],
              by simp [evalWord, hs, ha], rfl⟩
  | advice q =>
      intro n h
      obtain ⟨hq, h⟩ := queryN_spec h
      simp only [lower, hq, ite_true]
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> split at hw <;> cases hw
      next a ha =>
      exact ⟨by simp [ha, memAt, NExpr.toQ, EvalWord.toQ], by simp [evalWord, ha], rfl⟩
  | «instance» q =>
      intro n h
      obtain ⟨hq, h⟩ := queryN_spec h
      simp only [lower, hq, ite_true]
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩
      · split at hw
        · split at hw <;> cases hw
        · cases hw
      · split at hw
        · next hs =>
            split at hw <;> cases hw
            next a ha =>
            exact ⟨by simp [hs, ha, memAt, NExpr.toQ, EvalWord.toQ],
              by simp [evalWord, hs, ha], rfl⟩
        · next hs =>
            cases hw
            exact ⟨by simp [hs, NExpr.toQ, EvalWord.toQ], by simp [evalWord, hs], rfl⟩
  | challenge c =>
      intro n h
      obtain ⟨-, h⟩ := queryN_spec h
      simp only [lower]
      simp only [evalWord] at h
      rcases h with ⟨hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> split at hw <;> cases hw
      next a ha =>
      exact ⟨by simp [ha, memAt, NExpr.toQ, EvalWord.toQ], by simp [evalWord, ha], rfl⟩
  | negated a iha =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      obtain ⟨h1, h2⟩ := iha hx
      exact ⟨by simp only [lower, h1]; rfl, h2⟩
  | sum a b iha ihb =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨y, hy, h⟩ := bind_ok h
      cases h
      obtain ⟨h1, h2⟩ := iha hx
      obtain ⟨h3, h4⟩ := ihb hy
      exact ⟨by simp only [lower, h1, h3]; rfl, h2, h4⟩
  | product a b iha ihb =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨y, hy, h⟩ := bind_ok h
      cases h
      obtain ⟨h1, h2⟩ := iha hx
      obtain ⟨h3, h4⟩ := ihb hy
      exact ⟨by simp only [lower, h1, h3]; rfl, h2, h4⟩
  | scaled a c iha =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      obtain ⟨h1, h2⟩ := iha hx
      exact ⟨by simp only [lower, h1, NExpr.toQ, ZMod.natCast_zmod_val]; rfl, h2, hc c⟩

/-- The two compilers' expressions have the same value, and every word that is read is
    canonical. -/
theorem toQ_den (hp : p = frMod) {cfg : QCfg} {len : Nat} {dat m : Nat → U256}
    (hm : ∀ a, m a = dat (dIdx cfg len a)) {n : NExpr} (h : n.All (Named cs L))
    (hr : (n.toQ p).AllMem (Readable p cfg len L dat)) :
    (n.toQ p).den (memVal cfg len L dat) = n.den p m ∧ n.All (Query (EvalName cs L) m) := by
  induction n with
  | const c => exact ⟨rfl, h⟩
  | selector i => exact ⟨rfl, trivial⟩
  | col k i rot w =>
      have e : m w.addr = dat (dIdx cfg len (memAddr L w.toQ)) := by rw [hm, h.2]
      refine ⟨by simp only [NExpr.toQ, QExpr.den, NExpr.den, memVal, e], ⟨k, i, rot, rfl, h.1⟩, ?_⟩
      rw [e, HoldsAt.word hr, ← hp]
      exact frWord_toNat_lt (lt_word hp) _
  | neg a iha =>
      obtain ⟨h1, h2⟩ := iha h hr
      exact ⟨by simp only [NExpr.toQ, QExpr.den, NExpr.den, h1], h2⟩
  | sum a b iha ihb =>
      obtain ⟨h1, h2⟩ := iha h.1 hr.1
      obtain ⟨h3, h4⟩ := ihb h.2 hr.2
      exact ⟨by simp only [NExpr.toQ, QExpr.den, NExpr.den, h1, h3], h2, h4⟩
  | prod a b iha ihb =>
      obtain ⟨h1, h2⟩ := iha h.1 hr.1
      obtain ⟨h3, h4⟩ := ihb h.2 hr.2
      exact ⟨by simp only [NExpr.toQ, QExpr.den, NExpr.den, h1, h3], h2, h4⟩
  | scaled a c iha =>
      obtain ⟨h1, h2⟩ := iha h.1 hr.1
      exact ⟨by simp only [NExpr.toQ, QExpr.den, NExpr.den, h1], h2, h.2⟩

/-! ### The gate -/

variable {cfg : QCfg} {len : Nat} {ae fe ie ch : Array (Fr p)}

/-- **The lines of a gate compute the gate's value.**

    In words: let the generator accept the gate expression `e` (`hn`: every query has its
    evaluation's word) and the lines made from it (`hi`: no line reads a name that the fusion of
    limbs removed). If memory holds the evaluations the Reference verifier works with, then that
    verifier's evaluator gives `e` a value `v` without failing, and after the lines the gate's
    result has the canonical representative of `v`; and no line binds the name `r`.

    Hypotheses:
    * `hp`: the field's order is the number the contract reduces by; for the specification's `r` it
      is `frMod_eq_r`.
    * `hn`, `hi`: computed for a given key by `quotientParts`, which fails otherwise.
    * `hE`: see `EvalWords` for each field and the block that establishes it. `hm`: the memory the
      lines read, by address, is the data region, by word.

    What it does not say: which gates are accepted; that the text is Rust's.

    Used by `gateIdent_sem`. -/
theorem lines_correct (hp : p = frMod) {e : Expression (Fr p)} {n : NExpr} {t : Target}
    {gap : Option Nat} {i : QIdent} (hn : lowerN cs L e = .ok n)
    (hi : boundIdent (gateIdent n t gap) = .ok i) {dat m : Nat → U256}
    (hE : EvalWords cfg len cs L ae fe ie ch dat) (hm : ∀ a, m a = dat (dIdx cfg len a))
    (E0 : String → U256) :
    (∃ v : Fr p, Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e = .ok v ∧
      stepsDen m i.steps E0 i.res = frWord v) ∧ ∀ s ∈ i.steps, s.dst ≠ "r" := by
  -- Strategy: the value by `lower_correct` and `eval_comp`; the lines before the fusion give it to
  -- the result (`emit_spec`), are satisfied by the values they compute, and so are the fused ones.
  obtain ⟨hl, hN⟩ := lowerN_lower hp hn
  obtain ⟨hv, hr⟩ := lower_correct (lt_word hp) hE hl
  obtain ⟨hd, hQ⟩ := toQ_den hp hm hN hr
  have hC := eval_comp hp false hQ
  have G := emit_spec evalNaming (n.eval false) (Scope.empty (m := m) (E0 := E0)) hC.words
  have hS : Solves m (valAfter m E0 ((n.eval false).emit {}).2) (· ≠ "r")
      ((n.eval false).emit {}).2.lines := fun s hs => ⟨G.scope.val s hs, by
    rcases G.scope.dst s hs with ⟨k, -, h⟩ | ⟨w, ⟨k, c, rot, h, -⟩, -⟩
    · rw [h]; exact idxName_ne (by decide) k
    · rw [h]; intro h'
      have h' := congrArg (fun s => s.toList.length) h'
      simp only [colVar_toList, List.length_cons, List.length_append,
        show "r".toList.length = 1 by decide] at h'
      omega⟩
  have hF := fuseLimb7_solves ((n.eval false).emit {}).2.lines.length (K := [])
    (by intro a c h; cases h) hS
  unfold boundIdent at hi
  split at hi
  · next hu =>
      cases hi
      refine ⟨⟨_, hv, ?_⟩, fun s hs => (hF s hs).2⟩
      rw [hd, ← hC.val, ← G.val]
      exact solves_unique _ [] E0 hF (by simp) hu
  · cases hi

/-- **The printed block of a gate stores the gate's value.**

    In words: under the hypotheses of `lines_correct`, about the data region of the store `σ`, the
    block printed for the identity ends normally, with the canonical representative of the
    Reference verifier's value of `e` in the scratch word `stack[0]`, and changes nothing else.

    Hypotheses beyond those of `lines_correct`: `hr`: the main block binds `r` first and never
    assigns it. `hh`: the contract has the helpers the lines call, as printed; `quotientParts` lists
    them (`helpersOf`). `hD`: the builders and the interpreter place the data region at the same
    address; `checkMap` tests it.

    What it does not say: the fold of the value into the accumulators, which is the code after this
    block (`mainFoldPC`, `selFoldPC`).

    Used by: no theorem yet; meant for the theorem on the numerator. -/
theorem gateIdent_sem {C : Ctx} (env : ExecEnv) (ω : Oracle) (hp : p = frMod)
    {e : Expression (Fr p)} {n : NExpr} {t : Target} {gap : Option Nat} {i : QIdent}
    (hn : lowerN cs L e = .ok n) (hi : boundIdent (gateIdent n t gap) = .ok i) (M : MainMap)
    (hD : M.dataBase = cfg.dataAddr len) (V : Vars) (σ : Store)
    (hE : EvalWords cfg len cs L ae fe ie ch fun a => σ (.mem "data" a))
    (hr : look V "r" = some wordR)
    (hh : ∀ s ∈ i.steps, ∀ f, s.helper = some f → C.F.lookup f.name = some (PFn.sig f).2) :
    ∃ v : Fr p, Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e = .ok v ∧
      (identEvalPC M i).toACode.sem C env ω V σ =
        .next V (σ.set (.mem "stack" 0) (frWord v)) := by
  obtain ⟨⟨v, h1, h2⟩, h3⟩ := lines_correct hp hn hi hE (m := dataMem M.dataBase σ)
    (fun a => by rw [hD]; rfl) (valOf V)
  exact ⟨v, h1, by rw [sem_identEval C env ω M i V σ hr fun s hs => ⟨h3 s hs, hh s hs⟩, h2]⟩

end Midfall.Proofs.Quotient
