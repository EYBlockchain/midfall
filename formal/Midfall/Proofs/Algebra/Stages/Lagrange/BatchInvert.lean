import Midfall.Proofs.Algebra.Stages.Lagrange.BatchForward

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.BatchInvert: `batch_invert` inverts its inputs

## Purpose
The theorem of the helper `batch_invert`: called on `n ≥ 2` field elements it replaces each by its
inverse, or says that one of them is 0. Layer: algebra (SPEC §10), part 1, group W3 of
docs/STAGES.md.

## Main definitions
* `bwV`: the variables of the backward pass.
* `biBwd`, `biZero`, `biBack`: the backward loop; the test for a zero product; all statements after
  the call of the precompile.

## Main statements
* `biBwd_sem`: the backward loop inverts all values but the first two.
* `biBack_sem`: after the call, every value is replaced by its inverse.
* `biBody_sem`: the body of the helper, in both cases.
* `batchInvert_sem`: **the call of `batch_invert`.**

## Proof strategy
With `pr t = u 0 ⋯ u (t-1)`: the scratch holds `pr 2 … pr (n-1)`, and the frame gives `(pr n)⁻¹`.
Before backward round `t` the variable `all_inv` is `(pr (n-t))⁻¹`. The round takes the value
`v = u (n-1-t)`: `all_inv · pr (n-1-t) = v⁻¹` is stored (`inv_pr_mul`), and `all_inv · v` is the
next `all_inv` (`inv_pr_last`). After it the first two values are left, and `(u 0 · u 1)⁻¹` gives
both. A product in a field is 0 exactly when a factor is (`pr_ne_zero`), so the one test for zero
is a test of all inputs. The body is cut at the loops (`batchInvertI_eq`), and `biBody_sem` chains
the parts.

## Assumptions
`HonestPrecompiles`, for one call of `0x05` (`biBody_sem`, `batchInvert_sem`).

## Not covered
What the inputs are if one of them is 0: they are unchanged, but the statement only says which slots
may have changed. A call with `success = 0`, and one with fewer than two inputs.

## References
`Midfall/Ir/Blocks/BatchInvert.lean` (the code), `Lagrange/BatchForward.lean` (the first half).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Proofs.Algebra

/-! ### The backward pass -/

/-- The inverse of a product times the product without its last factor is the inverse of that
    factor. -/
theorem inv_pr_mul (u : ℕ → Fr r) (t : ℕ) (h : pr u t ≠ 0) :
    (pr u (t + 1))⁻¹ * pr u t = (u t)⁻¹ := by
  rw [pr_succ, mul_inv, mul_comm (pr u t)⁻¹, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The inverse of a product times its last factor is the inverse of the product without it. -/
theorem inv_pr_last (u : ℕ → Fr r) (t : ℕ) (h : u t ≠ 0) :
    (pr u (t + 1))⁻¹ * u t = (pr u t)⁻¹ := by
  rw [pr_succ, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- The variables of the backward pass: `ai` is the inverse of the product of the values that are
    not done, `sm` the address of the second value. -/
def bwV (sm mp gm cb a e c : U256) (ai g : Fr r) : Vars :=
  ("second_mptr", sm) :: ("first_mptr", a) :: ("all_inv", wd ai) :: biV mp gm cb a e c 1 g

/-- The backward loop, as code. -/
def biBwd (b : BatchAt) : ACode :=
  .forN b.fwd [] (.op2 .lt (av "second_mptr") (av "mptr")) (fun _ => [])
    fun t => toACodeL (batchBwdPC b t)

/-- **The backward loop**: all values but the first two are inverted in place, from the last one
    down; `all_inv` becomes the inverse of the product of the first two.

    In words: no value is 0 (`h0`), the inputs are at `rd[i …]` (`hu`) and the products in the
    scratch (`hp`, from `biFwd_sem`), and `all_inv` is the inverse of the product of all. Round `t`
    writes the inverse of value `n - 1 - t` over it. Used by `biBack_sem`. -/
theorem biBwd_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (b : BatchAt) (hn : 2 ≤ b.n)
    (hd : b.rd ≠ b.rs) (σ : Store) (u : ℕ → Fr r) (h0 : ∀ e < b.n, u e ≠ 0)
    (hu : ∀ e < b.n, σ (.mem b.rd (b.i + e)) = wd (u e))
    (hp : ∀ t < b.fwd, σ (.mem b.rs (b.j + t)) = wd (pr u (t + 2)))
    (sm mp gm cb a e c : U256) (g : Fr r) :
    ∃ mp' gm', (biBwd b).sem C env ω (bwV sm mp gm cb a e c (pr u b.n)⁻¹ g) σ =
      .next (bwV sm mp' gm' cb a e c (pr u 2)⁻¹ g)
        (writes σ b.rd (fun t => b.i + (b.n - 1) - t) (fun t => wd (u (b.n - 1 - t))⁻¹) b.fwd) := by
  let st : U256 → U256 := fun w => Op2.eval .sub w (BitVec.ofNat 256 0x20)
  have hf : b.fwd = b.n - 2 := rfl
  have h := forN_sem (C := C) (env := env) (ω := ω) (n := b.fwd) (init := [])
    (c := .op2 .lt (av "second_mptr") (av "mptr")) (post := fun _ => [])
    (body := fun t => toACodeL (batchBwdPC b t)) (V := bwV sm mp gm cb a e c (pr u b.n)⁻¹ g)
    (σ := σ)
    (fun t => bwV sm (st^[t] mp) (st^[t] gm) cb a e c (pr u (b.n - t))⁻¹ g)
    (fun t => ("inv", wd (u (b.n - 1 - t))⁻¹) ::
      bwV sm (st^[t + 1] mp) (st^[t + 1] gm) cb a e c (pr u (b.n - (t + 1)))⁻¹ g)
    (fun t => bwV sm (st^[t + 1] mp) (st^[t + 1] gm) cb a e c (pr u (b.n - (t + 1)))⁻¹ g)
    (fun t => bwV sm (st^[t + 1] mp) (st^[t + 1] gm) cb a e c (pr u (b.n - (t + 1)))⁻¹ g)
    (writes σ b.rd (fun t => b.i + (b.n - 1) - t) (fun t => wd (u (b.n - 1 - t))⁻¹)) rfl
    (fun t ht => by
      have e1 : b.n - t = b.n - 1 - t + 1 := by omega
      have e2 : b.n - (t + 1) = b.n - 1 - t := by omega
      have h1 : writes σ b.rd (fun t => b.i + (b.n - 1) - t) (fun t => wd (u (b.n - 1 - t))⁻¹) t
          (.mem b.rs (b.j + (b.fwd - 1) - t)) = wd (pr u (b.n - 1 - t)) := by
        rw [writes_reg _ _ _ _ _ _ hd.symm,
          show b.j + (b.fwd - 1) - t = b.j + (b.fwd - 1 - t) by omega, hp _ (by omega)]
        congr 2; omega
      have h2 : writes σ b.rd (fun t => b.i + (b.n - 1) - t) (fun t => wd (u (b.n - 1 - t))⁻¹) t
          (.mem b.rd (b.i + (b.n - 1) - t)) = wd (u (b.n - 1 - t)) := by
        rw [writes_not _ _ _ _ _ fun s hs h => by have := (Slot.mem.inj h).2; omega,
          show b.i + (b.n - 1) - t = b.i + (b.n - 1 - t) by omega, hu _ (by omega)]
      have h3 := inv_pr_mul u (b.n - 1 - t) ((pr_ne_zero u _).mpr fun e he => h0 e (by omega))
      have h4 := inv_pr_last u (b.n - 1 - t) (h0 _ (by omega))
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e1, e2]
      simp only [batchBwdPC, bwV, biV]
      line [h1, h2, wd_mul, h3, h4]
      rfl)
    (fun t _ => restoreV_cons _ _ _ rfl) (fun t _ => rfl) (fun t _ => restoreV_same _ _ rfl)
  rw [show b.n - b.fwd = 2 by omega] at h
  exact ⟨_, _, h.trans (congrArg (Res.next · _) (restoreV_same _ _ rfl))⟩

/-- The statements of `batch_invert` after the call of the precompile. -/
def biBack (b : BatchAt) : List ACode :=
  [.letE "all_inv" (.load (av "gp_mptr") b.rs (b.j + b.fwd)), .letE "first_mptr" (av "mptr_start"),
    .letE "second_mptr" (.op2 .add (av "first_mptr") (al 0x20)),
    .assign "gp_mptr" (.op2 .sub (av "gp_mptr") (al 0x20))] ++ biBwd b ::
  [.letE "inv_first" (.op3 .mulmod (av "all_inv") (.load (av "second_mptr") b.rd (b.i + 1))
      (av "r")),
    .letE "inv_second" (.op3 .mulmod (av "all_inv") (.load (av "first_mptr") b.rd b.i) (av "r")),
    .store (av "first_mptr") b.rd b.i (av "inv_first"),
    .store (av "second_mptr") b.rd (b.i + 1) (av "inv_second")]

/-- **After the call every value is replaced by its inverse.**

    In words: no value is 0, the inputs and the products are in place, and the first word of the
    frame is the inverse of the product of all values (`hi`, from `modexpFrame_sem`). Then the
    statements after the call end normally, each input is replaced by its inverse, and only the
    inputs have changed. `D` are the variables that the statements add; `ret` keeps the value 1.
    Used by `biBody_sem`. -/
theorem biBack_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (b : BatchAt) (hn : 2 ≤ b.n)
    (hd : b.rd ≠ b.rs) (σ : Store) (u : ℕ → Fr r) (h0 : ∀ e < b.n, u e ≠ 0)
    (hu : ∀ e < b.n, σ (.mem b.rd (b.i + e)) = wd (u e))
    (hp : ∀ t < b.fwd, σ (.mem b.rs (b.j + t)) = wd (pr u (t + 2)))
    (hi : σ (.mem b.rs (b.j + b.fwd)) = wd (pr u b.n)⁻¹) (mp gm cb a e c : U256) (g : Fr r) :
    ∃ D mp' gm' σ', semL C env ω (biBack b) (biV mp gm cb a e c 1 g) σ =
        .next (D ++ biV mp' gm' cb a e c 1 g) σ' ∧
      (∀ e < b.n, σ' (.mem b.rd (b.i + e)) = wd (u e)⁻¹) ∧
      ∀ k, ¬ cells b.rd b.i b.n k → σ' k = σ k := by
  have hf : b.fwd = b.n - 2 := rfl
  let sm := Op2.eval .add a (BitVec.ofNat 256 0x20)
  let gm₁ := Op2.eval .sub gm (BitVec.ofNat 256 0x20)
  have h1 : semL C env ω [.letE "all_inv" (.load (av "gp_mptr") b.rs (b.j + b.fwd)),
      .letE "first_mptr" (av "mptr_start"),
      .letE "second_mptr" (.op2 .add (av "first_mptr") (al 0x20)),
      .assign "gp_mptr" (.op2 .sub (av "gp_mptr") (al 0x20))] (biV mp gm cb a e c 1 g) σ =
      .next (bwV sm mp gm₁ cb a e c (pr u b.n)⁻¹ g) σ := by
    simp only [bwV, biV]
    line [hi]
    rfl
  obtain ⟨mp', gm', h2⟩ := biBwd_sem C env ω b hn hd σ u h0 hu hp sm mp gm₁ cb a e c g
  set τ := writes σ b.rd (fun t => b.i + (b.n - 1) - t) (fun t => wd (u (b.n - 1 - t))⁻¹) b.fwd
    with hτ
  have hlow : ∀ e < 2, τ (.mem b.rd (b.i + e)) = wd (u e) := fun e he => by
    rw [hτ, writes_not _ _ _ _ _ fun s hs h => by have := (Slot.mem.inj h).2; omega]
    exact hu e (by omega)
  have hl0 : τ (.mem b.rd b.i) = wd (u 0) := hlow 0 (by omega)
  have hl1 := hlow 1 (by omega)
  have p2 : pr u 2 = u 0 * u 1 := by rw [pr_succ, pr_succ]; simp [pr]
  have e1 : (pr u 2)⁻¹ * u 1 = (u 0)⁻¹ := by
    rw [p2, mul_inv, mul_assoc, inv_mul_cancel₀ (h0 1 (by omega)), mul_one]
  have e2 : (pr u 2)⁻¹ * u 0 = (u 1)⁻¹ := by
    rw [p2, mul_comm (u 0), mul_inv, mul_assoc, inv_mul_cancel₀ (h0 0 (by omega)), mul_one]
  refine ⟨[("inv_second", wd (u 1)⁻¹), ("inv_first", wd (u 0)⁻¹), ("second_mptr", sm),
    ("first_mptr", a), ("all_inv", wd (pr u 2)⁻¹)], mp', gm',
    (τ.set (.mem b.rd b.i) (wd (u 0)⁻¹)).set (.mem b.rd (b.i + 1)) (wd (u 1)⁻¹), ?_, ?_, ?_⟩
  · refine (semL_append_next _ h1).trans ((semL_cons_next _ h2).trans ?_)
    simp only [bwV, biV]
    line [hl0, hl1, wd_mul, e1, e2]
    rfl
  · intro e he
    simp only [Store.set, Slot.mem.injEq, true_and]
    rcases Nat.lt_or_ge e 2 with h | h
    · rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_left rfl]
    · have h3 := writes_at σ b.rd (fun t => b.i + (b.n - 1) - t) (fun t => wd (u (b.n - 1 - t))⁻¹)
        (t := b.n - 1 - e) b.fwd (fun s hs t ht h => by omega) (by omega)
      rw [show b.i + (b.n - 1) - (b.n - 1 - e) = b.i + e by omega,
        show b.n - 1 - (b.n - 1 - e) = e by omega] at h3
      rw [ite_eq_right (by omega), ite_eq_right (by omega), hτ, h3]
  · intro k hk
    have hk0 : k ≠ .mem b.rd b.i := fun h => hk ⟨0, by omega, h⟩
    have hk1 : k ≠ .mem b.rd (b.i + 1) := fun h => hk ⟨1, by omega, h⟩
    simp only [Store.set, hk0, hk1, ite_false, hτ]
    exact writes_not _ _ _ _ _ fun t ht h => hk ⟨b.n - 1 - t, by omega, by rw [h]; congr 1; omega⟩

/-! ### The call -/

/-- The statements between the forward loop and the frame: the last product and its test. -/
def biZero (b : BatchAt) : List ACode :=
  [.assign "gp" (.op3 .mulmod (av "gp") (.load (av "mptr") b.rd (b.i + 1 + b.fwd)) (av "r")),
    .ifNZ (.op1 .iszero (av "gp")) [.assign "ret" (al 0), .leave]]

/-- The body of `batch_invert`, cut into the pieces above. -/
theorem batchInvertI_eq (b : BatchAt) : batchInvertI b = biHead b ++ biFwd b :: (biZero b ++
    (toACodeL (modexpFramePC [.blank, c' "Invert the total product once."] "gp_mptr" "gp" b.rs
      (b.j + b.fwd) (b.s + 1)) ++ biBack b)) := rfl

/-- **The body of `batch_invert`**: with a value 0 it leaves with the result 0; otherwise it ends
    with the result 1 and the inverses.

    Stated on the helper's own variables, with the parameters as `batchInvert_sem` binds them; `D`
    is what the body adds in front of them. The slots written are the inputs and the first `n + 4`
    words of the scratch: `n - 2` products and a frame of 6 words. -/
theorem biBody_sem {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) (C : Ctx) (env : ExecEnv) (b : BatchAt) (hn : 2 ≤ b.n)
    (hd : b.rd ≠ b.rs) (u : ℕ → Fr r) (σ : Store) (a : ℕ) (ha : a + 32 * b.n < 2 ^ 256)
    (c : U256) (hu : ∀ e < b.n, σ (.mem b.rd (b.i + e)) = wd (u e)) :
    ∃ D σ', semL C env (.ordinary Pc) (batchInvertI b) [("success", 1),
        ("mptr_start", BitVec.ofNat 256 a), ("mptr_end", BitVec.ofNat 256 (a + 32 * b.n)),
        ("scratch_mptr", c), ("r", rW), ("ret", 0)] σ =
        (if ∀ e < b.n, u e ≠ 0 then .next (D ++ [("success", 1),
          ("mptr_start", BitVec.ofNat 256 a), ("mptr_end", BitVec.ofNat 256 (a + 32 * b.n)),
          ("scratch_mptr", c), ("r", rW), ("ret", 1)]) σ'
        else .leave (D ++ [("success", 1),
          ("mptr_start", BitVec.ofNat 256 a), ("mptr_end", BitVec.ofNat 256 (a + 32 * b.n)),
          ("scratch_mptr", c), ("r", rW), ("ret", 0)]) σ') ∧
      ((∀ e < b.n, u e ≠ 0) → ∀ e < b.n, σ' (.mem b.rd (b.i + e)) = wd (u e)⁻¹) ∧
      ∀ k, ¬ cells b.rd b.i b.n k → ¬ cells b.rs b.j (b.n + 4) k → σ' k = σ k := by
  have hf : b.fwd = b.n - 2 := rfl
  have h1 := biHead_sem C env (.ordinary Pc) b hn σ a ha c 0 (pr u 1) (by
    rw [show pr u 1 = u 0 by rw [pr_succ]; simp [pr]]; exact hu 0 (by omega))
  obtain ⟨mp, gm, h2⟩ := biFwd_sem C env (.ordinary Pc) b hn hd σ u hu (BitVec.ofNat 256 (a + 32)) c
    (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 a) (BitVec.ofNat 256 (a + 32 * b.n)) c
  set τ := writes σ b.rs (fun t => b.j + t) (fun t => wd (pr u (t + 2))) b.fwd with hτ
  have hτd : ∀ i, τ (.mem b.rd i) = σ (.mem b.rd i) := fun i => writes_reg _ _ _ _ _ _ hd
  have hτk : ∀ k, ¬ cells b.rs b.j (b.n + 4) k → τ k = σ k := fun k hk =>
    writes_other _ _ _ fun ⟨t, ht, h⟩ => hk ⟨t, by omega, h⟩
  have hlast : τ (.mem b.rd (b.i + 1 + b.fwd)) = wd (u (b.fwd + 1)) := by
    rw [hτd, ← hu _ (by omega)]; congr 2; omega
  have hpr : pr u (b.fwd + 1) * u (b.fwd + 1) = pr u b.n := by
    rw [← pr_succ, show b.fwd + 1 + 1 = b.n by omega]
  -- the last product and its test
  have h3 : ∀ rest, semL C env (.ordinary Pc) (biZero b ++ rest) (biV mp gm
      (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 a) (BitVec.ofNat 256 (a + 32 * b.n)) c 1
        (pr u (b.fwd + 1))) τ = if pr u b.n = 0 then .leave (biV mp gm
      (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 a) (BitVec.ofNat 256 (a + 32 * b.n)) c 0
        (pr u b.n)) τ else semL C env (.ordinary Pc) rest (biV mp gm
      (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 a) (BitVec.ofNat 256 (a + 32 * b.n)) c 1
        (pr u b.n)) τ := by
    intro rest
    by_cases hz : pr u b.n = 0
    · rw [ite_eq_left hz]
      simp only [biZero, List.cons_append, List.nil_append, biV]
      line [hlast, wd_mul, hpr, hz, show wd 0 = 0 by simp [wd],
        show Op1.eval .iszero (0 : U256) = 1 from rfl, ne_eq, one_ne_zero, not_false_iff, blockRes]
      rfl
    · rw [ite_eq_right hz]
      have hz' : Op1.eval .iszero (wd (pr u b.n)) = 0 := by
        show YulSemantics.EVM.b2w (decide (wd (pr u b.n) = 0)) = 0
        rw [decide_eq_false fun h => hz ((wd_eq_zero _).mp h)]; rfl
      simp only [biZero, List.cons_append, List.nil_append, biV]
      line [hlast, wd_mul, hpr, hz', ne_eq, not_true_eq_false]
  rw [batchInvertI_eq, semL_append_next _ h1, semL_cons_next _ h2, h3]
  by_cases hz : pr u b.n = 0
  · have hz' : ¬ ∀ e < b.n, u e ≠ 0 := fun h => (pr_ne_zero u _).mpr h hz
    refine ⟨[("mptr", mp), ("gp", wd (pr u b.n)), ("gp_mptr", gm),
      ("count_bytes", BitVec.ofNat 256 (32 * b.n))], τ, ?_, fun h => absurd h hz',
      fun k _ hk => hτk k hk⟩
    rw [ite_eq_left hz, ite_eq_right hz']
    rfl
  · have h0 := (pr_ne_zero u _).mp hz
    obtain ⟨τ', h4, hi, hf4⟩ := modexpFrame_sem hP C env (biV mp gm (BitVec.ofNat 256 (32 * b.n))
      (BitVec.ofNat 256 a) (BitVec.ofNat 256 (a + 32 * b.n)) c 1 (pr u b.n)) τ
      [.blank, c' "Invert the total product once."] "gp_mptr" "gp" b.rs (b.j + b.fwd) (b.s + 1) hz
      rfl rfl
    obtain ⟨D, mp', gm', σ', h5, hinv, hf5⟩ := biBack_sem C env (.ordinary Pc) b hn hd τ' u h0
      (fun e he => (hf4 _ fun ⟨_, _, h⟩ => hd (Slot.mem.inj h).1).trans ((hτd _).trans (hu e he)))
      (fun t ht => (hf4 _ fun ⟨s, _, h⟩ => by have := (Slot.mem.inj h).2; omega).trans
        (writes_up _ _ _ ht)) hi mp gm
      (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 a) (BitVec.ofNat 256 (a + 32 * b.n)) c
      (pr u b.n)
    refine ⟨D ++ [("mptr", mp'), ("gp", wd (pr u b.n)), ("gp_mptr", gm'),
      ("count_bytes", BitVec.ofNat 256 (32 * b.n))], σ', ?_, fun _ => hinv,
      fun k hk hk' => (hf5 k hk).trans ((hf4 k fun ⟨s, hs, h⟩ =>
        hk' ⟨b.fwd + s, by omega, by rw [h, Nat.add_assoc]⟩).trans (hτk k hk'))⟩
    rw [ite_eq_right hz, ite_eq_left h0, semL_append_next _ h4]
    refine h5.trans ?_
    rw [List.append_assoc]
    rfl

/-- **`batch_invert` inverts its inputs, or says that one is zero.**

    In words: call `batch_invert(success, start, end, scratch, r)` on `n ≥ 2` words that are the
    values `u 0 … u (n-1)`, with `success = 1`. The call ends normally. If no value is 0, it returns
    1 and every input word is replaced by the inverse. If some value is 0, it returns 0; of the
    inputs nothing is said then. It writes the inputs and the first `n + 4` words of the scratch
    only.

    The addresses matter: the helper compares `end - start` with 0 and 32 (`he₁`, `he₂`). `hF`: the
    helper is in the table of functions. `hd`: inputs and scratch are different regions.

    Honest precompile used: `0x05` once, on the frame `[32, 32, 32, a, r-2, r]` with `a ≠ 0`; its
    answer is `a^(r-2) = a⁻¹`. Used by `denominators_sem`. -/
theorem batchInvert_sem {C : Ctx} {env : ExecEnv} {Pc : Precompiles}
    {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) (b : BatchAt) (hn : 2 ≤ b.n) (hd : b.rd ≠ b.rs)
    (hF : C.F.lookup "batch_invert" = some (PFn.sig (batchInvertPF b)).2) (u : ℕ → Fr r)
    (V : Vars) (σ : Store) (e₁ e₂ e₃ : AExpr) (a : ℕ)
    (he₁ : e₁.eval env V σ = BitVec.ofNat 256 a)
    (he₂ : e₂.eval env V σ = BitVec.ofNat 256 (a + 32 * b.n)) (ha : a + 32 * b.n < 2 ^ 256)
    (hs : look V "success" = some 1) (hr : look V "r" = some rW)
    (hu : ∀ e < b.n, σ (.mem b.rd (b.i + e)) = wd (u e)) :
    ∃ σ', (ACode.call false ["success"] "batch_invert" [av "success", e₁, e₂, e₃, av "r"]
        (batchInvertI b)).sem C env (.ordinary Pc) V σ =
          .next (vset V "success" (if ∀ e < b.n, u e ≠ 0 then 1 else 0)) σ' ∧
      ((∀ e < b.n, u e ≠ 0) → ∀ e < b.n, σ' (.mem b.rd (b.i + e)) = wd (u e)⁻¹) ∧
      ∀ k, ¬ cells b.rd b.i b.n k → ¬ cells b.rs b.j (b.n + 4) k → σ' k = σ k := by
  obtain ⟨D, σ', h, h1, h2⟩ := biBody_sem hP C env b hn hd u σ a ha (e₃.eval env V σ) hu
  refine ⟨σ', ?_, h1, h2⟩
  have hf : fnEnv (PFn.sig (batchInvertPF b)).2 ([av "success", e₁, e₂, e₃, av "r"].map
      (AExpr.eval env V σ)) = [("success", 1),
        ("mptr_start", BitVec.ofNat 256 a), ("mptr_end", BitVec.ofNat 256 (a + 32 * b.n)),
        ("scratch_mptr", e₃.eval env V σ), ("r", rW), ("ret", 0)] := by
    simp only [List.map_cons, List.map_nil, he₁, he₂, AExpr.eval, hs, hr, Option.getD_some]
    rfl
  rw [ACode.sem, hF]
  dsimp only
  rw [hf, h]
  by_cases h0 : ∀ e < b.n, u e ≠ 0
  · rw [ite_eq_left h0, ite_eq_left h0, blockRes, restoreV_own _ D _ (by rfl)]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0, blockRes, restoreV_own _ D _ (by rfl)]
    rfl

end Midfall.Proofs.Algebra.Stages
