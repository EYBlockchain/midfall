import Midfall.Proofs.Algebra.Stages.Lagrange.Pieces

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.BatchForward: the products of `batch_invert`

## Purpose
The helper `batch_invert` inverts `n` field elements with one call of the modular exponentiation:
it multiplies all of them (forward), inverts the product, and divides back (backward). This file
proves the first two steps; the backward pass and the theorem of the call are in
`Lagrange/BatchInvert.lean`. Layer: algebra (SPEC §10), part 1, group W3 of docs/STAGES.md.

## Main definitions
* `pr u t`: the product of the first `t` values.
* `modStore`: the store after the six stores of a frame for `modexp`.
* `biV`: the variables of the helper, by name.
* `biHead`, `biFwd`: the first lines of the body, and its forward loop.

## Main statements
* `modexpFrame_sem`: **a frame and its call invert a nonzero scalar.**
* `biHead_sem`: with two inputs or more the early exits are not taken.
* `biFwd_sem`: **the forward loop leaves the products of the first 2, 3, … `n - 1` values** in the
  scratch.

## Proof strategy
The frame `[32, 32, 32, a, r - 2, r]` is the one of `scalar_inv`; its honest answer is
`siIn_honest` (`Word/Modexp.lean`), the bytes of `a^(r-2) = a⁻¹`. The loop is `forN_flat`: after `t`
rounds the running product is `pr u (t + 1)`. The two cursors are kept as iterates of "add 32",
because the meaning never uses their values.

## Assumptions
`HonestPrecompiles`, for one call of `0x05` (`siIn_field`, `modexpFrame_sem`).

## Not covered
The case of one input (`batchOnePC`): the Lagrange block always inverts three or more.

## References
`Midfall/Ir/Blocks/BatchInvert.lean` (the code), `Word/Modexp.lean` (`siIn`, `siIn_honest`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Yul.Bytes
open Midfall.Ir.Bytes (wordBytes wordsBytes)

/-! ### The inversion of one scalar -/

/-- The inverse of a scalar read back from its word. -/
theorem inv_wd_val (a : Scal) : (((wd a).toNat : ZMod Midfall.Yul.blsR)⁻¹).val = (a⁻¹).val := by
  rw [wd_toNat]
  exact congrArg (fun x : Scal => x⁻¹.val) (ZMod.natCast_zmod_val a)

/-- The word of a scalar is below the modulus. -/
theorem wd_lt (a : Scal) : (wd a).toNat < frMod := by
  rw [wd_toNat, frMod_eq_r]; exact ZMod.val_lt a

/-- The word of a nonzero scalar is positive. -/
theorem wd_pos {a : Scal} (h : a ≠ 0) : 0 < (wd a).toNat := by
  rw [wd_toNat]; exact Nat.pos_of_ne_zero fun h' => h ((ZMod.val_eq_zero a).mp h')

/-- **The answer to the inversion's frame, in the field**: the bytes of `a⁻¹`, for `a ≠ 0`. -/
theorem siIn_field {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) {a : Scal} (h : a ≠ 0) :
    Pc (BitVec.ofNat 256 5) (siIn (wd a)) = some (Bytes.wordBytes (wd a⁻¹)) := by
  rw [siIn_honest Pc product hP _ (wd_pos h) (wd_lt a), wordBytes_eq, wd_toNat a⁻¹, inv_wd_val,
    show Midfall.Yul.wordBytes = 32 from rfl]

/-- The store after the six stores of a frame at `reg[j … j+5]`, for the argument `x` and the
    modulus `R`. -/
def modStore (σ : Store) (reg : RegionName) (j : ℕ) (x R : U256) : Store :=
  (((((σ.set (.mem reg j) (BitVec.ofNat 256 32)).set (.mem reg (j + 1))
    (BitVec.ofNat 256 32)).set (.mem reg (j + 2)) (BitVec.ofNat 256 32)).set (.mem reg (j + 3))
    x).set (.mem reg (j + 4)) (Op2.eval .sub R (BitVec.ofNat 256 2))).set (.mem reg (j + 5)) R

/-- The six stores of a frame. Stated for any modulus `R`: with the number itself in place of `R`
    the kernel's check of this proof is too deep. -/
theorem modStores_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (reg : RegionName) (j : ℕ)
    (p x : String) (w : U256) (V : Vars) (σ : Store) (hx : look V x = some w) {R : U256}
    (hr : look V "r" = some R) :
    semL C env ω
        [.store (.op2 .add (av p) (al 0x00)) reg j (al 32),
          .store (.op2 .add (av p) (al 0x20)) reg (j + 1) (al 32),
          .store (.op2 .add (av p) (al 0x40)) reg (j + 2) (al 32),
          .store (.op2 .add (av p) (al 0x60)) reg (j + 3) (av x),
          .store (.op2 .add (av p) (al 0x80)) reg (j + 4) (.op2 .sub (av "r") (al 2)),
          .store (.op2 .add (av p) (al 0xa0)) reg (j + 5) (av "r")] V σ =
      .next V (modStore σ reg j w R) := by
  simp only [semL, ACode.sem, AExpr.eval, hx, hr, Option.getD_some, modStore]

/-- **A `modexp` frame and its call invert a nonzero scalar.**

    In words: `x` holds the word of `a ≠ 0`. The lines `modexpFramePC` end normally; `ret` is then
    1, the first word of the frame holds the word of `a⁻¹`, and only the six words of the frame
    have changed.

    Honest precompile used: `0x05` once, on the frame `[32, 32, 32, a, r - 2, r]`. -/
theorem modexpFrame_sem {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store)
    (t : List Trivia) (p x : String) (reg : RegionName) (j s : ℕ) {a : Fr r} (ha : a ≠ 0)
    (hx : look V x = some (wd a)) (hr : look V "r" = some rW) :
    ∃ σ', semL C env (.ordinary Pc) (toACodeL (modexpFramePC t p x reg j s)) V σ =
        .next (vset V "ret" 1) σ' ∧ σ' (.mem reg j) = wd a⁻¹ ∧
      ∀ k, ¬ cells reg j 6 k → σ' k = σ k := by
  let io : CallIO := ⟨5, av p, reg, j, 6, av p, reg, j, 1, none⟩
  have hin : io.input (modStore σ reg j (wd a) rW) = siIn (wd a) := by
    simp [siIn, CallIO.input, Bytes.wordsBytes, List.range_succ, frameStore, Store.set, modStore,
      io, Op2.eval]
  have hlen : io.lenOk (wordBytes (wd a⁻¹)) = true := by
    simp [CallIO.lenOk, Bytes.wordBytes, io]
  have hans : Pc (BitVec.ofNat 256 5) (io.input (modStore σ reg j (wd a) rW)) =
      some (wordBytes (wd a⁻¹)) := by rw [hin, siIn_field hP ha]
  refine ⟨Store.setOut (modStore σ reg j (wd a) rW) io (wordBytes (wd a⁻¹)), ?_, ?_, ?_⟩
  · have hcall : (ACode.callFlag s "ret" io).sem C env (.ordinary Pc) V
        (modStore σ reg j (wd a) rW) = .next (vset V "ret" 1)
          (Store.setOut (modStore σ reg j (wd a) rW) io (wordBytes (wd a⁻¹))) := by
      rw [ACode.sem, Oracle.ordinary, show io.addr = 5 from rfl, hans]
      dsimp only
      rw [hlen]
      rfl
    exact (semL_append_next [_] (modStores_sem C env _ reg j p x _ V σ hx hr)).trans
      ((semL_single _ _ _).trans hcall)
  · show (if reg = reg ∧ j ≤ j ∧ j < j + 1 then _ else _) = _
    rw [ite_eq_left ⟨rfl, Nat.le_refl _, by omega⟩, CallIO.answer, Nat.sub_self,
      overlay_same_len _ _ (by simp [Bytes.wordBytes, Bytes.wordsBytes, io]),
      show 32 * 0 = 0 from rfl, wordFrom_wordBytes]
  · intro k hk
    have hne : ∀ i < 6, k ≠ .mem reg (j + i) := fun i hi h => hk ⟨i, hi, h⟩
    rw [setOut_other fun ⟨i, hi, h⟩ => hk ⟨i, by simp only [io] at hi; omega, h⟩]
    have h0 := hne 0 (by omega)
    rw [Nat.add_zero] at h0
    simp [modStore, Store.set, h0, hne 1, hne 2, hne 3, hne 4, hne 5]

/-! ### The forward pass -/

/-- The product of the first `t` values. -/
def pr (u : ℕ → Fr r) (t : ℕ) : Fr r := ∏ i ∈ Finset.range t, u i

/-- One value more. -/
theorem pr_succ (u : ℕ → Fr r) (t : ℕ) : pr u (t + 1) = pr u t * u t := Finset.prod_range_succ _ _

/-- The product is 0 exactly when a value is. -/
theorem pr_ne_zero (u : ℕ → Fr r) (n : ℕ) : pr u n ≠ 0 ↔ ∀ e < n, u e ≠ 0 := by
  rw [pr, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_range]

/-- **The variables of `batch_invert`** between the early exits and the backward pass: `mp` and `gm`
    are the two cursors, `g` the running product, `cb` the number of bytes; the last six are the
    parameters and the result. -/
def biV (mp gm cb a e c ρ : U256) (g : Fr r) : Vars :=
  [("mptr", mp), ("gp", wd g), ("gp_mptr", gm), ("count_bytes", cb), ("success", 1),
    ("mptr_start", a), ("mptr_end", e), ("scratch_mptr", c), ("r", rW), ("ret", ρ)]

/-- The statements of `batch_invert` before the forward loop, decorations dropped: the early exits,
    and the start of the forward pass. `batchInvertI_eq` checks them against the builder. -/
def biHead (b : BatchAt) : List ACode :=
  [.assign "ret" (av "success"), .ifNZ (.op1 .iszero (av "ret")) [.leave],
    .ifNZ (.op2 .lt (av "mptr_end") (av "mptr_start")) [.assign "ret" (al 0), .leave],
    .letE "count_bytes" (.op2 .sub (av "mptr_end") (av "mptr_start")),
    .ifNZ (.op1 .iszero (av "count_bytes")) [.leave],
    .ifNZ (.op2 .eq (av "count_bytes") (al 0x20)) (toACodeL (batchOnePC b)),
    .letE "gp_mptr" (av "scratch_mptr"), .letE "gp" (.load (av "mptr_start") b.rd b.i),
    .letE "mptr" (.op2 .add (av "mptr_start") (al 0x20))]

/-- **The early exits are not taken**, and the forward pass starts with the first value.

    In words: let `success` be 1 and the input be `n ≥ 2` words from the address `a` on, the first
    one the word of `u₀`. Then `end ≥ start`, and `end - start` is neither 0 nor 32, so the first
    lines go on; the running product is `u₀`, and no memory is written. `ha` makes the
    comparison of addresses one of numbers. Used by `biBody_sem`. -/
theorem biHead_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (b : BatchAt) (hn : 2 ≤ b.n) (σ : Store)
    (a : ℕ) (ha : a + 32 * b.n < 2 ^ 256) (c ρ : U256) (u₀ : Fr r)
    (hu : σ (.mem b.rd b.i) = wd u₀) :
    semL C env ω (biHead b) [("success", 1), ("mptr_start", BitVec.ofNat 256 a),
      ("mptr_end", BitVec.ofNat 256 (a + 32 * b.n)), ("scratch_mptr", c), ("r", rW), ("ret", ρ)] σ =
      .next (biV (BitVec.ofNat 256 (a + 32)) c (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 a)
        (BitVec.ofNat 256 (a + 32 * b.n)) c 1 u₀) σ := by
  have h1 : Op2.eval .lt (BitVec.ofNat 256 (a + 32 * b.n)) (BitVec.ofNat 256 a) = 0 := by
    have : ¬ (a + 32 * b.n) % 2 ^ 256 < a % 2 ^ 256 := by
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Op2.eval, BitVec.ult, BitVec.toNat_ofNat, this, decide_false]
    rfl
  have h2 : Op2.eval .sub (BitVec.ofNat 256 (a + 32 * b.n)) (BitVec.ofNat 256 a) =
      BitVec.ofNat 256 (32 * b.n) := by
    rw [Nat.add_comm, Op2.eval, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have h3 : ∀ m, m < 2 ^ 256 → 32 * b.n ≠ m → BitVec.ofNat 256 (32 * b.n) ≠ BitVec.ofNat 256 m := by
    intro m hm hne h
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hm] at h
    exact hne h
  have h4 : Op1.eval .iszero (BitVec.ofNat 256 (32 * b.n)) = 0 := by
    have : BitVec.ofNat 256 (32 * b.n) ≠ 0 := h3 0 (by decide) (by omega)
    simp only [Op1.eval, this, decide_false]
    rfl
  have h5 : Op2.eval .eq (BitVec.ofNat 256 (32 * b.n)) (BitVec.ofNat 256 0x20) = 0 := by
    simp only [Op2.eval, h3 0x20 (by decide) (by omega), decide_false]
    rfl
  have h6 : Op1.eval .iszero (1 : U256) = 0 := rfl
  rw [biHead]
  generalize toACodeL (batchOnePC b) = one
  line [h1, h2, h4, h5, h6, hu, ne_eq, not_true_eq_false, eval_add]
  rfl

/-- The forward loop, as code. -/
def biFwd (b : BatchAt) : ACode :=
  .forN b.fwd [] (.op2 .lt (av "mptr") (.op2 .sub (av "mptr_end") (al 0x20))) (fun _ => [])
    fun t => toACodeL (batchFwdPC b t)

/-- **The forward loop**: `gp` becomes the product of all values but the last, and prefix `t` in the
    scratch is the product of the first `t + 2` values.

    In words: the inputs at `rd[i …]` are the values `u 0 … u (n-1)`. The loop runs `n - 2` rounds
    and ends normally; the two cursors end somewhere (`mp'`, `gm'`), the inputs are unchanged.
    `hd`: the scratch is another region than the inputs. Used by `biBody_sem`. -/
theorem biFwd_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (b : BatchAt) (hn : 2 ≤ b.n)
    (hd : b.rd ≠ b.rs) (σ : Store) (u : ℕ → Fr r)
    (hu : ∀ e < b.n, σ (.mem b.rd (b.i + e)) = wd (u e))
    (mp gm cb a e c : U256) :
    ∃ mp' gm', (biFwd b).sem C env ω (biV mp gm cb a e c 1 (pr u 1)) σ =
      .next (biV mp' gm' cb a e c 1 (pr u (b.fwd + 1)))
        (writes σ b.rs (fun t => b.j + t) (fun t => wd (pr u (t + 2))) b.fwd) := by
  let st : U256 → U256 := fun w => Op2.eval .add w (BitVec.ofNat 256 0x20)
  have h := forN_flat (C := C) (env := env) (ω := ω) (n := b.fwd) (init := [])
    (c := .op2 .lt (av "mptr") (.op2 .sub (av "mptr_end") (al 0x20))) (post := fun _ => [])
    (body := fun t => toACodeL (batchFwdPC b t)) (V := biV mp gm cb a e c 1 (pr u 1)) (σ := σ)
    (fun t => biV (st^[t] mp) (st^[t] gm) cb a e c 1 (pr u (t + 1)))
    (fun t => biV (st^[t + 1] mp) (st^[t + 1] gm) cb a e c 1 (pr u (t + 2)))
    (writes σ b.rs (fun t => b.j + t) (fun t => wd (pr u (t + 2))))
    (fun _ => rfl) (fun _ => rfl) rfl
    (fun t ht => by
      have hf : b.fwd = b.n - 2 := rfl
      have h1 : writes σ b.rs (fun t => b.j + t) (fun t => wd (pr u (t + 2))) t
          (.mem b.rd (b.i + 1 + t)) = wd (u (t + 1)) := by
        rw [writes_reg _ _ _ _ _ _ hd, ← hu (t + 1) (by omega)]
        congr 2; omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [batchFwdPC, biV]
      line [h1, wd_mul, ← pr_succ]
      rfl)
    (fun t _ => rfl)
  exact ⟨_, _, h.trans (congrArg (Res.next · _) (restoreV_same _ _ rfl))⟩

end Midfall.Proofs.Algebra.Stages
