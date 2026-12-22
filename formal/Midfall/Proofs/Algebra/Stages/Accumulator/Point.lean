import Midfall.Proofs.Algebra.Stages.Accumulator.Coord

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Point: two coordinates are decoded, checked and stored

## Purpose
The part of `load_acc_point` that reads a point which is not flagged as the identity. Layer: algebra
(SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
* `coordWords4`: the four words of a point with two coordinates; none for `(0, 0)`.
* `pointStore`: the store after the four words are written.
* `coreA`: the code of that part.

## Main statements
* `pointWords_coords`: `pointWords` with no flag or the flag 0 is `coordWords4`.
* `joint_check`: the code's test of the pair is "both coordinates exist and one is not 0".
* `core_sem`: **the two calls, the test and the four stores.**

## Proof strategy
Two calls of `load_acc_coord` (`accCoord_sem`), then straight-line code. A coordinate below the
modulus is 0 exactly when its two words are (`coord_zero`), so the code's `or` of the four words
tests that the pair is not `(0, 0)`.

## Assumptions
None.

## Not covered
The flag of the identity and the call itself: `Load.lean`.

## References
Template `templates/partials/verifier/AccumulatorHelpers.yul` (`load_acc_point`);
`Midfall/Ir/Blocks/Accumulator.lean` (`accPointCorePC`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc
open Midfall.Halo2 (accFpModulus)
open Midfall.Reference (accCoord accCoord_lt)

/-! ### Two coordinates -/

/-- The four words of the point with two coordinates, if both exist and are not both 0. -/
def coordWords4 : Option ℕ → Option ℕ → Option (ℕ → U256)
  | some x, some y => if x = 0 ∧ y = 0 then none else
      some fun j => [coordHi x, coordLo x, coordHi y, coordLo y].getD j 0
  | _, _ => none

/-- `pointWords` without a flag, or with the flag 0. -/
theorem pointWords_coords {flag : Option ℕ} (h : flag = none ∨ flag = some 0) (a0 a1 a2 a3 : ℕ) :
    pointWords flag a0 a1 a2 a3 = coordWords4 (accCoord a0 a1) (accCoord a2 a3) := by
  have h1 : flag ≠ some 1 := by rcases h with rfl | rfl <;> simp
  rw [pointWords, ite_eq_right h1, ite_eq_left h]
  cases accCoord a0 a1 <;> cases accCoord a2 a3 <;> rfl

/-- **The call for a coordinate**, with its flag as a truth value. -/
theorem accCoord_call {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store}
    {kind : AccKind} (hF : ∀ f ∈ accDecodersPF kind 7 0, C.F.lookup f.name = some (PFn.sig f).2 ∨
      f.name = "load_acc_point")
    (o h l : String) (src : AExpr) (s a b : ℕ)
    (hs : src.eval env V σ = BitVec.ofNat 256 s) (hs' : s + 64 < 2 ^ 256)
    (hb : look V "bits" = some 56) (hn : look V "n" = some 7)
    (hB : look V "base" = some (BitVec.ofNat 256 (2 ^ 56)))
    (hL : look V "limbs_per_word" = some 4)
    (ha : a < 2 ^ 256) (hb' : b < 2 ^ 256) (hwa : wordFrom env.calldata s = BitVec.ofNat 256 a)
    (hwb : wordFrom env.calldata (s + 32) = BitVec.ofNat 256 b) :
    ∃ hi lo : U256, (ACode.call true [o, h, l] "load_acc_coord" [src, av "bits", av "n", av "base",
        av "limbs_per_word"] (toACodeL (accCoordPF kind 7).body)).sem C env ω V σ =
          .next ((o, b2w (accCoord a b).isSome) :: (h, hi) :: (l, lo) :: V) σ ∧
      ∀ x, accCoord a b = some x → hi = coordHi x ∧ lo = coordLo x := by
  obtain ⟨ok, hi, lo, h1, h2⟩ := accCoord_sem C env ω V σ kind hF o h l src (av "bits") (av "n")
    (av "base") (av "limbs_per_word") s a b hs hs' (by simp [AExpr.eval, hb])
    (by simp [AExpr.eval, hn]) (by simp [AExpr.eval, hB]) (by simp [AExpr.eval, hL]) ha hb' hwa hwb
  refine ⟨hi, lo, ?_, ?_⟩
  · rw [h1]
    cases hc : accCoord a b <;> rw [hc] at h2
    · rw [show ok = 0 from h2]; rfl
    · rw [show ok = 1 from h2.1]; rfl
  · intro x hx
    rw [hx] at h2
    exact ⟨h2.2.1, h2.2.2⟩

/-- The two words of a coordinate are 0 exactly when it is. -/
theorem coord_zero {x : ℕ} (hx : x < accFpModulus) : (coordHi x = 0 ∧ coordLo x = 0) ↔ x = 0 := by
  have h1 : x / 2 ^ 256 < 2 ^ 256 :=
    Nat.lt_trans (Midfall.Halo2.eipCoord_hi_lt_128 x hx) (by decide)
  rw [coordHi, coordLo, show (0 : U256) = BitVec.ofNat 256 0 from rfl,
    Yul.ofNat_inj_lt h1 (by decide), Yul.ofNat_inj_lt (Nat.mod_lt _ (by decide)) (by decide)]
  omega

/-- The store after the four stores of a point at `data[i …]`. -/
def pointStore (σ : Store) (i : ℕ) (w : ℕ → U256) : Store :=
  (((σ.set (.mem "data" i) (w 0)).set (.mem "data" (i + 1)) (w 1)).set (.mem "data" (i + 2))
    (w 2)).set (.mem "data" (i + 3)) (w 3)

/-- The four words are where they were written. -/
theorem pointStore_at (σ : Store) (i : ℕ) (w : ℕ → U256) (j : ℕ) (hj : j < 4) :
    pointStore σ i w (.mem "data" (i + j)) = w j := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [pointStore, Store.set]

/-- The other slots are unchanged. -/
theorem pointStore_other (σ : Store) (i : ℕ) (w : ℕ → U256) (k : Slot)
    (hk : ∀ j < 4, k ≠ .mem "data" (i + j)) : pointStore σ i w k = σ k := by
  have h0 := hk 0 (by omega)
  rw [Nat.add_zero] at h0
  simp [pointStore, Store.set, h0, hk 1, hk 2, hk 3]

/-- The joint check of the two coordinates, on the words: both exist and one is not 0. -/
theorem joint_check {c d : Option ℕ} {xh xl yh yl : U256} (m : Bool)
    (hc : ∀ x, c = some x → xh = coordHi x ∧ xl = coordLo x)
    (hd : ∀ x, d = some x → yh = coordHi x ∧ yl = coordLo x)
    (hc' : ∀ x, c = some x → x < accFpModulus) (hd' : ∀ x, d = some x → x < accFpModulus) :
    Op2.eval .and (b2w (m && (c.isSome && d.isSome)))
        (Op1.eval .iszero (Op1.eval .iszero (Op2.eval .or (Op2.eval .or xh xl)
          (Op2.eval .or yh yl)))) =
      b2w (m && (coordWords4 c d).isSome) := by
  have hor : ∀ u v : U256, Op2.eval .or u v = 0 ↔ u = 0 ∧ v = 0 := fun u v => by
    show u ||| v = 0 ↔ _
    exact BitVec.or_eq_zero_iff
  rw [show ∀ u : U256, Op1.eval .iszero (Op1.eval .iszero u) = b2w (!decide (u = 0)) from
    fun _ => iszero_b2w _, and_b2w]
  congr 1
  match c, d with
  | none, none => simp [coordWords4]
  | none, some y => simp [coordWords4]
  | some x, none => simp [coordWords4]
  | some x, some y =>
      obtain ⟨rfl, rfl⟩ := hc x rfl
      obtain ⟨rfl, rfl⟩ := hd y rfl
      have h1 : (Op2.eval .or (Op2.eval .or (coordHi x) (coordLo x))
          (Op2.eval .or (coordHi y) (coordLo y)) = 0) ↔ (x = 0 ∧ y = 0) := by
        rw [hor, hor, hor, coord_zero (hc' x rfl), coord_zero (hd' y rfl)]
      simp only [h1, coordWords4]
      by_cases h : x = 0 ∧ y = 0
      · simp [h]
      · rw [ite_eq_right h, decide_eq_false h]; simp

/-! ### The core of the decoder -/

/-- The lines of `load_acc_point` for a point that is not flagged as the identity. -/
def coreA (kind : AccKind) (i : ℕ) (ok2 : AExpr) : List ACode :=
  [.call true ["x_ok", "x_hi", "x_lo"] "load_acc_coord" [av "src", av "bits", av "n", av "base",
      av "limbs_per_word"] (toACodeL (accCoordPF kind 7).body),
    .call true ["y_ok", "y_hi", "y_lo"] "load_acc_coord" [.op2 .add (av "src")
      (.op2 .mul (av "coord_words") (al 0x20)), av "bits", av "n", av "base",
      av "limbs_per_word"] (toACodeL (accCoordPF kind 7).body),
    .assign "ok" ok2,
    .letE "decoded_zero" (.op1 .iszero (.op2 .or (.op2 .or (av "x_hi") (av "x_lo"))
      (.op2 .or (av "y_hi") (av "y_lo")))),
    .assign "ok" (.op2 .and (av "ok") (.op1 .iszero (av "decoded_zero"))),
    .store (av "dst") "data" i (av "x_hi"),
    .store (.op2 .add (av "dst") (al 0x20)) "data" (i + 1) (av "x_lo"),
    .store (.op2 .add (av "dst") (al 0x40)) "data" (i + 2) (av "y_hi"),
    .store (.op2 .add (av "dst") (al 0x60)) "data" (i + 3) (av "y_lo")]

/-- **Two coordinates are decoded, checked and stored.**

    In words: `a0 … a3` are the calldata words at byte `s`, the variables have the parameters of
    the helper, and `ok2` is an expression whose value is `m` and "both coordinates exist". Then
    `ok` becomes 1 if `m` holds and `coordWords4` has a value, else 0. The four words are written
    in both cases; they are `coordWords4` if that has a value.

    `D` are the variables that the lines add. `ok2` differs between the two encodings: with a flag
    it also contains the test of the flag. Used by `pointPair_sem`, `pointFlag_sem`. -/
theorem core_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store}
    {kind : AccKind} (hF : ∀ f ∈ accDecodersPF kind 7 0, C.F.lookup f.name = some (PFn.sig f).2 ∨
      f.name = "load_acc_point") (i : ℕ) (ok2 : AExpr) (m : Bool) (s a0 a1 a2 a3 : ℕ)
    (hok : ∀ (x y : Bool) (xh xl yh yl : U256), ok2.eval env (("y_ok", b2w y) :: ("y_hi", yh) ::
      ("y_lo", yl) :: ("x_ok", b2w x) :: ("x_hi", xh) :: ("x_lo", xl) :: V) σ =
        b2w (m && (x && y)))
    (hs : look V "src" = some (BitVec.ofNat 256 s)) (hs' : s + 128 < 2 ^ 256)
    (hb : look V "bits" = some 56) (hn : look V "n" = some 7)
    (hB : look V "base" = some (BitVec.ofNat 256 (2 ^ 56)))
    (hL : look V "limbs_per_word" = some 4)
    (hW : look V "coord_words" = some (BitVec.ofNat 256 2)) (hk : "ok" ∈ V.map Prod.fst)
    (h0 : a0 < 2 ^ 256) (h1 : a1 < 2 ^ 256) (h2 : a2 < 2 ^ 256) (h3 : a3 < 2 ^ 256)
    (w0 : wordFrom env.calldata s = BitVec.ofNat 256 a0)
    (w1 : wordFrom env.calldata (s + 32) = BitVec.ofNat 256 a1)
    (w2 : wordFrom env.calldata (s + 64) = BitVec.ofNat 256 a2)
    (w3 : wordFrom env.calldata (s + 64 + 32) = BitVec.ofNat 256 a3) :
    ∃ (D : Vars) (ws : ℕ → U256), semL C env ω (coreA kind i ok2) V σ =
        .next (D ++ vset V "ok"
          (b2w (m && (coordWords4 (accCoord a0 a1) (accCoord a2 a3)).isSome)))
          (pointStore σ i ws) ∧
      ∀ w, coordWords4 (accCoord a0 a1) (accCoord a2 a3) = some w → ∀ j < 4, ws j = w j := by
  obtain ⟨xh, xl, e1, f1⟩ := accCoord_call (env := env) (ω := ω) (σ := σ) hF "x_ok" "x_hi" "x_lo"
    (av "src") s a0 a1 (by simp [AExpr.eval, hs]) (by omega) hb hn hB hL h0 h1 w0 w1
  obtain ⟨yh, yl, e2, f2⟩ := accCoord_call (env := env) (ω := ω) (σ := σ)
    (V := ("x_ok", b2w (accCoord a0 a1).isSome) :: ("x_hi", xh) :: ("x_lo", xl) :: V) hF
    "y_ok" "y_hi" "y_lo" (.op2 .add (av "src") (.op2 .mul (av "coord_words") (al 0x20)))
    (s + 64) a2 a3 (by simp [AExpr.eval, look_cons, hs, hW, eval_mul, eval_add]) (by omega)
    (by simp [look_cons, hb]) (by simp [look_cons, hn]) (by simp [look_cons, hB])
    (by simp [look_cons, hL]) h2 h3 w2 w3
  have hj := joint_check m f1 f2 (fun x h => accCoord_lt h) (fun x h => accCoord_lt h)
  refine ⟨[("decoded_zero", Op1.eval .iszero (Op2.eval .or (Op2.eval .or xh xl)
      (Op2.eval .or yh yl))), ("y_ok", b2w (accCoord a2 a3).isSome), ("y_hi", yh), ("y_lo", yl),
      ("x_ok", b2w (accCoord a0 a1).isSome), ("x_hi", xh), ("x_lo", xl)],
    fun j => [xh, xl, yh, yl].getD j 0,
    (semL_cons_next _ e1).trans ((semL_cons_next _ e2).trans ?_), ?_⟩
  · have hk' : ∀ w, look (vset V "ok" w) "ok" = some w := fun w => look_vset_same _ _ _ hk
    line [hok, hk', vset_vset_same, hj]
    rfl
  · intro w hw j hj
    generalize accCoord a0 a1 = c at *
    generalize accCoord a2 a3 = d at *
    match c, d, hw with
    | some x, some y, hw =>
        obtain ⟨rfl, rfl⟩ := f1 x rfl
        obtain ⟨rfl, rfl⟩ := f2 y rfl
        rw [coordWords4] at hw
        split at hw
        · cases hw
        · cases hw; rfl

end Midfall.Proofs.Algebra.Stages
