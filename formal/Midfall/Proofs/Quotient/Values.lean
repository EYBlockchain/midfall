import Midfall.Proofs.Quotient.Names
import Midfall.Proofs.Quotient.Run

/-!
# Midfall.Proofs.Quotient.Values: the emitter computes the expression's value in the field

## Purpose
The first half of the emitter of the gates computed as Yul (`NExpr.eval`,
`Midfall/Ir/Blocks/Quotient/Emit.lean`) rewrites an expression: it opens the sums, gathers the
constants and the coefficients modulo `r`, drops the terms with coefficient 0, and recognises fifth
powers. This file proves that none of this changes the value. Layer: algebra (SPEC §3), for the
generator (§7.4).

## Main definitions
* `NExpr.den`: the value of an expression in the scalar field. `NExpr.All`: a property of its
  queries, and its constants are below `r`.
* `Comp`: a tree's word is the canonical representative of a given scalar.

## Main statements
* `terms_den`: flattening keeps the value: `k · e = c + Σ kᵢ · eᵢ`.
* `pow5Base_den`: a recognised fifth power is one.
* `eval_comp`: **the word of `e.eval h` is the representative of the value of `e`.**

## Proof strategy
One lemma per node of a tree (`Comp.add` and so on), from the facts on `addmod` and `mulmod`
(`mulmod_fr`, `addmod_fr`, `neg_fr`); then one lemma per function of the emitter, by induction on
the expression.

## Assumptions
None beyond the hypotheses of the theorems.

## References
SPEC §7.4; `Midfall/Proofs/Quotient/Run.lean` (the facts on `addmod` and `mulmod`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Algebra

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### Values of expressions -/

/-- **The value of an expression**, when memory holds the word `m a` at the address `a`: a query is
    the number in its word, as a scalar; a simple selector is 1. -/
def _root_.Midfall.Ir.Qvm.NExpr.den (p : ℕ) (m : Nat → U256) : NExpr → Fr p
  | .const c => c
  | .selector _ => 1
  | .col _ _ _ w => ((m w.addr).toNat : Fr p)
  | .neg a => -a.den p m
  | .sum a b => a.den p m + b.den p m
  | .prod a b => a.den p m * b.den p m
  | .scaled a c => a.den p m * c

/-- `Q` holds for every query of the expression that has a word, and every constant is below `r`. -/
def _root_.Midfall.Ir.Qvm.NExpr.All (Q : ColKind → Nat → Int → EvalWord → Prop) : NExpr → Prop
  | .const c => c < frMod
  | .selector _ => True
  | .col k i rot w => Q k i rot w
  | .neg a => a.All Q
  | .sum a b | .prod a b => a.All Q ∧ b.All Q
  | .scaled a c => a.All Q ∧ c < frMod

/-- **The tree computes the scalar `u`**: its word is `u`'s canonical representative, and its named
    words satisfy `P`. -/
structure Comp (P : String → EvalWord → Prop) (m : Nat → U256) (v : VExpr) (u : Fr p) : Prop where
  /-- The named words. -/
  words : v.Words P
  /-- The value. -/
  val : v.den m = frWord u

/-- What a query must satisfy: its name stands for its word, and the word is canonical. -/
def Query (P : String → EvalWord → Prop) (m : Nat → U256) (k : ColKind) (i : Nat) (rot : Int)
    (w : EvalWord) : Prop :=
  P (colVar k i rot) w ∧ (m w.addr).toNat < frMod

section
variable {P : String → EvalWord → Prop} {m : Nat → U256}

/-! ### One node -/

/-- `addmod` of representatives. -/
theorem addR_fr (hp : p = frMod) (a b : Fr p) : addR (frWord a) (frWord b) = frWord (a + b) := by
  rw [addR, show wordR = rW from rfl, addmod_fr hp, natCast_frWord_toNat (lt_word hp),
    natCast_frWord_toNat (lt_word hp)]

/-- `mulmod` of representatives. -/
theorem mulR_fr (hp : p = frMod) (a b : Fr p) : mulR (frWord a) (frWord b) = frWord (a * b) := by
  rw [mulR, show wordR = rW from rfl, mulmod_fr hp, natCast_frWord_toNat (lt_word hp),
    natCast_frWord_toNat (lt_word hp)]

/-- A number below `r` is the representative of its class. -/
theorem ofNat_fr (hp : p = frMod) {c : Nat} (hc : c < frMod) :
    BitVec.ofNat 256 c = frWord (c : Fr p) := by
  rw [frWord, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [hp]; exact hc)]

/-- A constant. -/
theorem Comp.lit (hp : p = frMod) {c : Nat} (hc : c < frMod) : Comp P m (.lit c) (c : Fr p) :=
  ⟨trivial, ofNat_fr hp hc⟩

/-- A query. -/
theorem Comp.word (hp : p = frMod) {x : String} {w : EvalWord} (h : P x w)
    (hc : (m w.addr).toNat < frMod) : Comp P m (.word x w) ((m w.addr).toNat : Fr p) :=
  ⟨h, by rw [← ofNat_fr hp hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl⟩

/-- A negation. -/
theorem Comp.neg (hp : p = frMod) {a : VExpr} {u : Fr p} (h : Comp P m a u) :
    Comp P m (.neg a) (-u) :=
  ⟨h.words, by rw [VExpr.den, h.val]; exact neg_fr hp u⟩

/-- A sum. -/
theorem Comp.add (hp : p = frMod) {a b : VExpr} {u v : Fr p} (h : Comp P m a u)
    (h' : Comp P m b v) : Comp P m (.add a b) (u + v) :=
  ⟨⟨h.words, h'.words⟩, by rw [VExpr.den, h.val, h'.val, addR_fr hp]⟩

/-- A product. -/
theorem Comp.mul (hp : p = frMod) {a b : VExpr} {u v : Fr p} (h : Comp P m a u)
    (h' : Comp P m b v) : Comp P m (.mul a b) (u * v) :=
  ⟨⟨h.words, h'.words⟩, by rw [VExpr.den, h.val, h'.val, mulR_fr hp]⟩

/-- A product of three. -/
theorem Comp.mul3 (hp : p = frMod) {a b c : VExpr} {u v w : Fr p} (h : Comp P m a u)
    (h' : Comp P m b v) (h'' : Comp P m c w) : Comp P m (.mul3 a b c) (u * v * w) :=
  ⟨⟨h.words, h'.words, h''.words⟩, by
    rw [VExpr.den, h.val, h'.val, h''.val, mulR_fr hp, mulR_fr hp]⟩

/-- A fifth power. -/
theorem Comp.pow5 (hp : p = frMod) {a : VExpr} {u : Fr p} (h : Comp P m a u) :
    Comp P m (.pow5 a) (u ^ 5) :=
  ⟨h.words, by
    rw [VExpr.den, h.val, mulR_fr hp, mulR_fr hp, mulR_fr hp]
    congr 1; ring⟩

/-! ### The emitter's functions -/

/-- The visitor keeps the value. -/
theorem visit_comp (hp : p = frMod) {e : NExpr} (h : e.All (Query P m)) :
    Comp P m e.visit (e.den p m) := by
  induction e with
  | const c => exact .lit hp h
  | selector i =>
      simpa [NExpr.den, NExpr.visit] using
        Comp.lit (p := p) (P := P) (m := m) hp (c := 1) (by decide)
  | col k i rot w => exact .word hp h.1 h.2
  | neg a iha => exact .neg hp (iha h)
  | sum a b iha ihb => exact .add hp (iha h.1) (ihb h.2)
  | prod a b iha ihb => exact .mul hp (iha h.1) (ihb h.2)
  | scaled a c iha => exact .mul hp (iha h.1) (.lit hp h.2)

/-- The factors of a product tree multiply to its value, and keep its properties. -/
theorem factors_den {Q : ColKind → Nat → Int → EvalWord → Prop} (e : NExpr) :
    (e.factors.map (NExpr.den p m)).prod = e.den p m ∧ (e.All Q → ∀ f ∈ e.factors, f.All Q) := by
  induction e with
  | prod a b iha ihb =>
      refine ⟨by simp [NExpr.factors, NExpr.den, iha.1, ihb.1], fun h f hf => ?_⟩
      rcases List.mem_append.mp hf with hf | hf
      · exact iha.2 h.1 f hf
      · exact ihb.2 h.2 f hf
  | _ => simp [NExpr.factors]

/-- **A recognised fifth power is one.** -/
theorem pow5Base_den {Q : ColKind → Nat → Int → EvalWord → Prop} {e b : NExpr}
    (h : e.pow5Base = some b) : e.den p m = b.den p m ^ 5 ∧ (e.All Q → b.All Q) := by
  unfold NExpr.pow5Base at h
  split at h
  · next b' bs hf =>
      split at h
      · next hb =>
          cases h
          have hr : bs = List.replicate 4 b := List.eq_replicate_iff.mpr
            ⟨hb.1, fun x hx => by simpa using List.all_eq_true.mp hb.2 x hx⟩
          obtain ⟨h1, h2⟩ := factors_den (p := p) (m := m) (Q := Q) e
          rw [hf, hr] at h1
          exact ⟨by rw [← h1]; simp [List.replicate]; ring, fun h => h2 h b (by simp [hf])⟩
      · cases h
  · cases h

/-- `basic` keeps the value. -/
theorem basic_comp (hp : p = frMod) (h5 : Bool) {e : NExpr} (h : e.All (Query P m)) :
    Comp P m (e.basic h5) (e.den p m) := by
  unfold NExpr.basic
  split
  · next b hb =>
      have hb : e.pow5Base = some b := by
        unfold NExpr.pow5? at hb; split at hb <;> simp_all
      obtain ⟨h1, h2⟩ := pow5Base_den (p := p) (m := m) (Q := Query P m) hb
      rw [h1]; exact .pow5 hp (visit_comp hp (h2 h))
  · exact visit_comp hp h

/-- `scaledTerm` multiplies by the coefficient. -/
theorem scaledTerm_comp (hp : p = frMod) (h5 : Bool) {e : NExpr} (h : e.All (Query P m)) {c : Nat}
    (hc : c < frMod) : Comp P m (e.scaledTerm h5 c) ((c : Fr p) * e.den p m) := by
  unfold NExpr.scaledTerm
  split
  · next a b _ =>
      split
      · next h1 =>
          subst h1; simpa [NExpr.den] using (basic_comp hp h5 h.1).mul hp (basic_comp hp h5 h.2)
      · rw [mul_comm]; exact (basic_comp hp h5 h.1).mul3 hp (basic_comp hp h5 h.2) (.lit hp hc)
  · split
    · next h1 => subst h1; simpa using basic_comp hp h5 h
    · rw [mul_comm]; exact (basic_comp hp h5 h).mul hp (.lit hp hc)

/-- The value of a list of scaled terms. -/
def termsDen (p : ℕ) (m : Nat → U256) (ts : List (Nat × NExpr)) : Fr p :=
  (ts.map fun t => (t.1 : Fr p) * t.2.den p m).sum

/-- **Flattening keeps the value**: `k · e = c + Σ kᵢ · eᵢ`, all coefficients below `r`. -/
theorem terms_den (hp : p = frMod) {Q : ColKind → Nat → Int → EvalWord → Prop} (e : NExpr) :
    ∀ k < frMod, (k : Fr p) * e.den p m = (e.terms k).1 + termsDen p m (e.terms k).2 ∧
      (e.terms k).1 < frMod ∧
      (e.All Q → ∀ t ∈ (e.terms k).2, t.1 < frMod ∧ t.2.All Q) := by
  have h0 : ((frMod : Nat) : Fr p) = 0 := by rw [← hp]; exact ZMod.natCast_self p
  have hmod : ∀ n : Nat, ((n % frMod : Nat) : Fr p) = n := fun n => by
    rw [← hp]; exact ZMod.natCast_mod n p
  have hlt : ∀ n, n % frMod < frMod := fun n => Nat.mod_lt _ (by decide)
  induction e with
  | const c => exact fun k _ => ⟨by simp [NExpr.terms, termsDen, NExpr.den, hmod], hlt _, by
      simp [NExpr.terms]⟩
  | neg a iha =>
      intro k hk
      obtain ⟨h1, h2, h3⟩ := iha _ (hlt (frMod - k))
      refine ⟨?_, h2, h3⟩
      simp only [NExpr.terms, NExpr.den]
      rw [← h1, hmod, Nat.cast_sub hk.le, h0]; ring
  | sum a b iha ihb =>
      intro k hk
      obtain ⟨h1, _, h3⟩ := iha k hk
      obtain ⟨h1', _, h3'⟩ := ihb k hk
      refine ⟨?_, hlt _, fun h t ht => ?_⟩
      · simp only [NExpr.terms, NExpr.den, termsDen, List.map_append, List.sum_append, hmod,
          Nat.cast_add]
        rw [mul_add, h1, h1']; simp only [termsDen]; ring
      · rcases List.mem_append.mp ht with ht | ht
        · exact h3 h.1 t ht
        · exact h3' h.2 t ht
  | scaled a c iha =>
      intro k _
      obtain ⟨h1, h2, h3⟩ := iha _ (hlt (k * c))
      refine ⟨?_, h2, fun h => h3 h.1⟩
      simp only [NExpr.terms, NExpr.den]
      rw [← h1, hmod]; push_cast; ring
  | _ => exact fun k hk => ⟨by simp [NExpr.terms, termsDen], by simp [NExpr.terms]; decide, by
      simpa [NExpr.terms] using fun h => ⟨hk, h⟩⟩

/-- Terms with coefficient 0 do not count. -/
theorem termsDen_filter (ts : List (Nat × NExpr)) :
    termsDen p m (ts.filter (·.1 ≠ 0)) = termsDen p m ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      simp only [termsDen] at ih ⊢
      by_cases h : t.1 = 0 <;> simp_all

/-- `sumV` is the sum. -/
theorem sumV_comp (hp : p = frMod) (h5 : Bool) {c : Nat} (hc : c < frMod)
    {ts : List (Nat × NExpr)} (h : ∀ t ∈ ts, t.1 < frMod ∧ t.2.All (Query P m)) :
    Comp P m (sumV h5 c ts) ((c : Fr p) + termsDen p m ts) := by
  have go : ∀ (ts : List (Nat × NExpr)) (v : VExpr) (u : Fr p), Comp P m v u →
      (∀ t ∈ ts, t.1 < frMod ∧ t.2.All (Query P m)) →
      Comp P m (ts.foldl (fun acc t => .add acc (t.2.scaledTerm h5 t.1)) v)
        (u + termsDen p m ts) := by
    intro ts
    induction ts with
    | nil => intro v u hv _; simpa [termsDen] using hv
    | cons t ts ih =>
        intro v u hv ht
        have := ih _ _ (hv.add hp (scaledTerm_comp hp h5 (ht t (by simp)).2 (ht t (by simp)).1))
          fun s hs => ht s (by simp [hs])
        simpa [termsDen, add_assoc] using this
  cases ts with
  | nil => simpa [sumV, termsDen] using Comp.lit (P := P) (m := m) hp hc
  | cons t ts =>
      have ht := scaledTerm_comp hp h5 (h t (by simp)).2 (h t (by simp)).1
      have hs := fun s hs => h s (List.mem_cons_of_mem t hs)
      simp only [sumV]
      split
      · next h0 => subst h0; simpa [termsDen] using go ts _ _ ht hs
      · simpa [termsDen, add_assoc] using go ts _ _ ((Comp.lit hp hc).add hp ht) hs

/-- **What the emitter computes is the expression's value.**

    In words: when every query of `e` has a name that stands for its word, and that word is a number
    below `r`, the tree `e.eval h5` has as its word the canonical representative of the value of `e`
    in the scalar field, with or without the helper for fifth powers (`h5`).

    Hypotheses: `hp`: the field's order is the number the contract reduces by; `h`: see `Query`; the
    transcript block rejects an evaluation that is not below `r`. For a larger word `sub(r, a)`
    wraps around and the negation is another number.

    What it does not say: how the lines are named (`emit_spec`).

    Used by the theorems of `Midfall.Proofs.Quotient.Lines`. -/
theorem eval_comp (hp : p = frMod) (h5 : Bool) {e : NExpr} (h : e.All (Query P m)) :
    Comp P m (e.eval h5) (e.den p m) := by
  unfold NExpr.eval
  dsimp only
  split
  · exact basic_comp hp h5 h
  · obtain ⟨h1, h2, h3⟩ := terms_den (p := p) (m := m) hp (Q := Query P m) e 1 (by decide)
    rw [Nat.cast_one, one_mul] at h1
    rw [h1, ← termsDen_filter]
    exact sumV_comp hp h5 h2 fun t ht => h3 h t (List.mem_filter.mp ht).1

end

end Midfall.Proofs.Quotient
