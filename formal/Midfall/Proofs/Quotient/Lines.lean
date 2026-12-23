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
* `EvalName`: the name `x` stands for the word `w` of some column's evaluation.
* `Named`: a query's word is the one `evalWord` gives, at the address the bytecode compiler reads.

## Main statements
* `colVar_inj`: two columns' variables have different names.
* `lowerN_named`: every query of a lowered expression has its column's word, every constant is
  below `r`.
* `lines_correct`: **the lines of a gate give its result the word of the value of the Reference
  verifier's evaluator**, the fusion of seven-limb chains included.
* `gateIdent_sem`: **the printed block of the gate stores that word.**

## Proof strategy
`lowerN_correct` gives the Reference verifier's value of the expression with its columns forgotten,
and says that every word read is canonical; `toQ_den` gives the same value to the expression with
its columns, `eval_comp` turns it into the word of the emitter's tree and `emit_spec` into the
value of the last name; `fuseLimb7_solves` and the test `boundIdent` keep it through the fusion.
The names of the columns cannot be confused: the first letter gives the kind, the digits up to the
next `_` the column, the rest the rotation.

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

/-- What `lowerN` gives for a query: the column's own word, at the address the bytecode compiler
    reads. -/
def Named (cs : ConstraintSystem (Fr p)) (L : QLayout) (k : ColKind) (i : Nat) (rot : Int)
    (w : EvalWord) : Prop :=
  evalWord cs L k i rot = .ok (some w) ∧ memAddr L w.toQ = w.addr

omit [Fact (Nat.Prime p)] in
/-- A word that `evalWord` gives is read at its own address by the bytecode compiler. -/
theorem named_of {k : ColKind} {c : Nat} {rot : Int} {w : EvalWord}
    (h : evalWord cs L k c rot = .ok (some w)) : Named cs L k c rot w := by
  refine ⟨h, ?_⟩
  cases w with
  | «at» a => rfl
  | sym s a =>
    cases k <;> simp only [evalWord] at h
    · split at h <;> cases h
    · split at h
      · cases h
      · split at h <;> cases h
    · split at h
      · split at h <;> cases h
      · cases h; rfl
    · split at h <;> cases h

/-- **Every query of a lowered expression has its column's word**, and every constant is below
    `r`: the emitter reads the words the bytecode compiler reads. -/
theorem lowerN_named (hp : p = frMod) : ∀ {e : Expression (Fr p)} {n : NExpr},
    lowerN cs L e = .ok n → n.All (Named cs L) := by
  -- Strategy: induction on the gate; a query has the word that `evalWord` gives (`queryN_spec`),
  -- a constant is a scalar's number.
  have hc : ∀ c : Fr p, c.val < frMod := fun c => by rw [← hp]; exact ZMod.val_lt c
  have hq : ∀ {b k c rot} {n : NExpr}, queryN cs L b k c rot = .ok n → n.All (Named cs L) :=
    fun h => by
      obtain ⟨-, ⟨-, rfl⟩ | ⟨w, hw, rfl⟩⟩ := queryN_spec h
      · trivial
      · exact named_of hw
  intro e
  induction e with
  | constant c => intro n h; cases h; exact hc c
  | selector s => intro n h; cases h
  | fixed q | advice q | «instance» q | challenge q => intro n h; exact hq h
  | negated a iha => intro n h; obtain ⟨x, hx, h⟩ := bind_ok h; cases h; exact iha (n := x) hx
  | sum a b iha ihb | product a b iha ihb =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      obtain ⟨y, hy, h⟩ := bind_ok h
      cases h
      exact ⟨iha (n := x) hx, ihb (n := y) hy⟩
  | scaled a c iha =>
      intro n h
      obtain ⟨x, hx, h⟩ := bind_ok h
      cases h
      exact ⟨iha (n := x) hx, hc c⟩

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
  -- Strategy: the value by `lowerN_correct` and `eval_comp`; the lines before the fusion give it to
  -- the result (`emit_spec`), are satisfied by the values they compute, and so are the fused ones.
  have hN := lowerN_named hp hn
  obtain ⟨hv, hr⟩ := lowerN_correct (lt_word hp) hE hn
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
    (hE : EvalWords cfg len cs L ae fe ie ch fun a => σ (.mem .data a))
    (hr : look V "r" = some wordR)
    (hh : ∀ s ∈ i.steps, ∀ f, s.helper = some f → C.F.lookup f.name = some (PFn.sig f).2) :
    ∃ v : Fr p, Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e = .ok v ∧
      (identEvalPC M i).toACode.sem C env ω V σ =
        .next V (σ.set (.mem .stack 0) (frWord v)) := by
  obtain ⟨⟨v, h1, h2⟩, h3⟩ := lines_correct hp hn hi hE (m := dataMem M.dataBase σ)
    (fun a => by rw [hD]; rfl) (valOf V)
  exact ⟨v, h1, by rw [sem_identEval C env ω M i V σ hr fun s hs => ⟨h3 s hs, hh s hs⟩, h2]⟩

end Midfall.Proofs.Quotient
