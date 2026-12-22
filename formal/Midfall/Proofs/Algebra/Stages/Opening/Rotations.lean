import Midfall.Proofs.Algebra.Stages.Opening.Rules
import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Proofs.Grouping.Opening

/-!
# Midfall.Proofs.Algebra.Stages.Opening.Rotations: the rotation points

## Purpose
Sub-block 1 of the opening section: for each distinct rotation `i` of the point sets, the opening
point `x·ω^i`. Layer: algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `RotsAt`: the state of the walk: the points of some rotations are written.

## Main statements
* `rotPoint_nat`, `rotPoint_neg`: the typed point of a rotation, forward and back.
* `storeRot_sem`, `stepRot_sem`: one store, one step.
* `rotations_refines`: **the block writes the rotation points.**

## Proof strategy
The code walks from `x` forward to the largest rotation, multiplying by `ω`, then from `x` back to
the smallest one, multiplying by `ω⁻¹`, and stores at each rotation that some set has. The invariant
of both walks is `RotsAt` for the interval of rotations passed. The list of distinct rotations has
no repetition (`distinctRots_spec`), so a store does not overwrite the point of another one.

## Assumptions
None: `x = 0` is included, and `ω⁻¹` is the key's word, whether or not it is the inverse of `ω`.

## Not covered
That the window is large enough: the values do not depend on it.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:858-940`; deployed contract lines 2796–2836;
`Midfall/Ir/Blocks/Opening/Rotations.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan)

/-- Every element of a list is between the running minimum and the running maximum. -/
theorem foldl_bounds (l : List ℤ) : ∀ a b : ℤ, l.foldl min a ≤ a ∧ b ≤ l.foldl max b ∧
    ∀ x ∈ l, l.foldl min a ≤ x ∧ x ≤ l.foldl max b := by
  induction l with
  | nil => simp
  | cons c l ih =>
      intro a b
      obtain ⟨h₁, h₂, h₃⟩ := ih (min a c) (max b c)
      simp only [List.foldl_cons]
      refine ⟨by omega, by omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact h₃ x hx

/-! ### Powers of the root of unity -/

section
variable {G : Type} (vk : VerifyingKey (Fr r) G) (x : Fr r)

/-- The point of a rotation forward. -/
theorem rotPoint_nat (k : ℕ) : rotPoint vk x (k : ℤ) = x * vk.domain.omega ^ k := by
  unfold rotPoint EvaluationDomain.rotateOmega
  simp only [Rotation.int, Int.natCast_nonneg, ite_true, Int.toNat_natCast, powVartime_eq]
  rfl

/-- The point of a rotation back. -/
theorem rotPoint_neg (k : ℕ) : rotPoint vk x (-((k : ℤ) + 1)) =
    x * vk.domain.omegaInv ^ (k + 1) := by
  unfold rotPoint EvaluationDomain.rotateOmega
  have h : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
  have h' : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
  simp only [Rotation.int, h, ite_false, powVartime_eq, h']
  rfl

end

/-! ### The walk -/

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {Pc : Precompiles}

/-- **The state of the walk**: the points of the rotations `i` with `D i` are written, and nothing
    outside the window has changed since the store `σ`. -/
def RotsAt (p : Plan) (vk : VerifyingKey (Fr r) G) (x : Fr r) (σ : Store) (D : ℤ → Prop)
    (τ : Store) : Prop :=
  (∀ k < p.opening.distinctRots.length, D (p.opening.distinctRots.getD k 0) →
    τ (.mem "data" (p.opening.ix .rotPoints + k)) =
      wd (rotPoint vk x (p.opening.distinctRots.getD k 0))) ∧
  ∀ k, ¬ rotationsW p k → τ k = σ k

/-- Fewer rotations. -/
theorem RotsAt.mono {p : Plan} {vk : VerifyingKey (Fr r) G} {x : Fr r} {σ τ : Store}
    {D D' : ℤ → Prop} (h : RotsAt p vk x σ D τ) (hD : ∀ i, D' i → D i) : RotsAt p vk x σ D' τ :=
  ⟨fun k hk hk' => h.1 k hk (hD _ hk'), h.2⟩

/-- **One store of the walk**: with the point of the rotation `i` in `x_pow_of_omega`, the statement
    writes the word of `i` if `i` is one of the distinct rotations. -/
theorem storeRot_sem {p : Plan} {vk : VerifyingKey (Fr r) G} {x : Fr r} {σ τ : Store}
    {D : ℤ → Prop} {V : Vars} {i : ℤ} (hV : Holds V "x_pow_of_omega" (rotPoint vk x i))
    (h : RotsAt p vk x σ D τ) :
    ∃ τ', semL C env ω (toACodeL (p.opening.storeRot i)) V τ = .next V τ' ∧
      RotsAt p vk x σ (fun j => D j ∨ j = i) τ' := by
  unfold OpeningSchedule.storeRot OpeningSchedule.rotIx
  cases hi : p.opening.distinctRots.idxOf? i with
  | none =>
      -- not a rotation of any set: nothing is stored
      have hn := List.idxOf?_eq_none_iff.mp hi
      refine ⟨τ, rfl, fun k hk hD => ?_, h.2⟩
      rcases hD with hD | hD
      · exact h.1 k hk hD
      · refine absurd ?_ hn
        rw [← hD, getD_lt _ _ hk]
        exact List.getElem_mem hk
  | some n =>
      obtain ⟨hn, he, -⟩ := List.idxOf?_eq_some_iff.mp hi
      have hv : (pv "x_pow_of_omega").toAExpr.eval env V τ = wd (rotPoint vk x i) := Ev.var hV
      refine ⟨τ.set (.mem "data" (p.opening.ix .rotPoints + n)) (wd (rotPoint vk x i)), ?_,
        fun k hk hD => ?_, fun k hk => ?_⟩
      · simp only [toACodeL, OpeningSchedule.winSt, PCode.toACode, semL, ACode.sem, hv]
      · by_cases hkn : k = n
        · subst hkn
          simp only [Store.set, ite_true, getD_lt _ _ hk, he]
        · -- another position holds another rotation: the list has no repetition
          have hne : p.opening.distinctRots.getD k 0 ≠ i := by
            rw [getD_lt _ _ hk, ← he]
            have hnd : p.opening.distinctRots.Nodup :=
              (distinctRots_spec p.opening).1.imp fun h => ne_of_lt h
            exact fun h => hkn (hnd.getElem_inj_iff.mp h)
          simp only [Store.set, Slot.mem.injEq, true_and, Nat.add_left_cancel_iff, hkn, ite_false]
          exact h.1 k hk (hD.resolve_right hne)
      · have hne : k ≠ .mem "data" (p.opening.ix .rotPoints + n) := fun h => hk ⟨n, hn, h⟩
        simp only [Store.set, hne, ite_false]
        exact h.2 k hk

/-- **One step of the walk**: the product in `x_pow_of_omega` is multiplied by the variable `w`,
    and the store of the rotation it arrives at. -/
theorem stepRot_sem {p : Plan} {vk : VerifyingKey (Fr r) G} {x : Fr r} {σ τ : Store}
    {D : ℤ → Prop} {V : Vars} {i : ℤ} {w : String} {a b : Fr r}
    (hr : look V "r" = some rW) (hw : w ≠ "x_pow_of_omega") (hb : Holds V w b)
    (hi : a * b = rotPoint vk x i) (h : RotsAt p vk x σ D τ) :
    ∃ τ', semL C env ω (toACodeL (p.opening.stepRot w i)) (("x_pow_of_omega", wd a) :: V) τ =
        .next (("x_pow_of_omega", wd (rotPoint vk x i)) :: V) τ' ∧
      RotsAt p vk x σ (fun j => D j ∨ j = i) τ' := by
  obtain ⟨τ', h₁, h₂⟩ := storeRot_sem (C := C) (env := env) (ω := ω)
    (V := ("x_pow_of_omega", wd (rotPoint vk x i)) :: V) (Holds.new ..) h
  refine ⟨τ', ?_, h₂⟩
  have hv : (pmulmod (pv "x_pow_of_omega") (pv w) (pv "r")).toAExpr.eval env
      (("x_pow_of_omega", wd a) :: V) τ = wd (rotPoint vk x i) := by
    rw [← hi]
    refine Ev.mul (by simpa [look_cons] using hr) (.var (.new ..)) (.var ?_)
    rw [Holds, look_cons, ite_eq_right (Ne.symm hw)]; exact hb
  rw [OpeningSchedule.stepRot, toACodeL, semL, PCode.toACode, ACode.sem, hv]
  simpa [vset] using h₁

/-- **The rotation points.**

    Reading: from `x` at `X_MPTR` and `ω`, `ω⁻¹` in the key, the block writes, for each distinct
    rotation `i` in increasing order, the opening point `x·ω^i` (`ω⁻¹` for a negative `i`), and
    nothing else. It never rejects.

    No hypothesis on the plan, on `x` (0 included) or on `ω`: `rotPoint` multiplies by the key's
    `omegaInv` for a negative rotation, as the code does, whether or not it is the inverse.

    Strategy: the four variables; the store of the rotation 0; the walk forward, whose invariant is
    "the rotations `0, …, k` are written"; the walk back from `x`, "`-k, …, max`". Every distinct
    rotation is between the smallest and the largest (`foldl_bounds`). -/
theorem rotations_refines (C : Ctx) (env : ExecEnv) (p : Plan)
    (vk : VerifyingKey (Fr r) G) :
    RefinesIn (rotationsW p)
      (fun (x : Fr r) σ => σ (.mem "data" (p.opening.ix .x)) = wd x ∧
        σ (.mem "vk" 4) = wd vk.domain.omega ∧ σ (.mem "vk" 5) = wd vk.domain.omegaInv)
      (RepRots p vk) some (semL C env (Oracle.ordinary Pc) (rotationsC p)) := by
  refine refinesIn_own (f := id) fun x V σ hV ⟨hx, ho, hi⟩ => ?_
  set L := p.opening.distinctRots with hL
  obtain ⟨hmin, hmax, hin⟩ := foldl_bounds L 0 0
  let A₀ : Vars := [("omega_inv", wd vk.domain.omegaInv), ("omega", wd vk.domain.omega),
    ("x", wd x)]
  let V₀ : Vars := A₀ ++ V
  have hr : look V₀ "r" = some rW := by simpa [V₀, A₀, look_cons] using hV.2
  have h0 : rotPoint vk x 0 = x := by simpa using rotPoint_nat vk x 0
  -- the four variables
  have e₁ : semL C env (Oracle.ordinary Pc) (toACodeL
      [.pre [c' s!"{p.opening.distinctRots.length} distinct rotation(s)"]
          (.letE "x" (p.opening.ld .x)),
        .letE "omega" (.load (p.opening.keyAdr "OMEGA_MPTR" 4) "vk" 4),
        .letE "omega_inv" (.load (p.opening.keyAdr "OMEGA_INV_MPTR" 5) "vk" 5),
        .letE "x_pow_of_omega" (pv "x")]) V σ =
      .next (("x_pow_of_omega", wd (rotPoint vk x 0)) :: V₀) σ := by
    simp [toACodeL, PCode.toACode, PExpr.toAExpr, OpeningSchedule.ld, semL, ACode.sem, AExpr.eval,
      look_cons, hx, ho, hi, h0, V₀, A₀]
  -- the point of the rotation 0
  obtain ⟨τ₂, e₂, r₂⟩ := storeRot_sem (C := C) (env := env) (ω := Oracle.ordinary Pc) (p := p)
    (vk := vk) (x := x) (σ := σ) (D := fun _ => False)
    (V := ("x_pow_of_omega", wd (rotPoint vk x 0)) :: V₀) (.new ..)
    ⟨fun _ _ h => h.elim, fun _ _ => rfl⟩
  -- forward
  obtain ⟨V₃, τ₃, e₃, rfl, r₃⟩ := semL_up (C := C) (env := env) (ω := Oracle.ordinary Pc)
    (fun k => toACodeL (p.opening.stepRot "omega" (k + 1)))
    (fun k W τ => W = ("x_pow_of_omega", wd (rotPoint vk x k)) :: V₀ ∧
      RotsAt p vk x σ (fun j => 0 ≤ j ∧ j ≤ k) τ) (L.foldl max 0).toNat
    (fun k _ W τ ⟨hW, hτ⟩ => by
      subst hW
      obtain ⟨τ', h₁, h₂⟩ := stepRot_sem (C := C) (env := env) (ω := Oracle.ordinary Pc)
        (a := rotPoint vk x k) (i := (k : ℤ) + 1) (w := "omega") hr (by decide)
        (by simp [Holds, V₀, A₀, look_cons] : Holds V₀ "omega" vk.domain.omega)
        (by rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by simp, rotPoint_nat, rotPoint_nat]; ring) hτ
      exact ⟨_, τ', h₁, by simp, h₂.mono fun j hj => by push_cast at hj; omega⟩)
    _ τ₂ ⟨rfl, r₂.mono fun j hj => by simp at hj; omega⟩
  -- back
  obtain ⟨A, τ₄, e₄, r₄⟩ : ∃ A τ', semL C env (Oracle.ordinary Pc)
      (toACodeL (if (L.foldl min 0).natAbs = 0 then [] else
        .assign "x_pow_of_omega" (pv "x") :: (List.range (L.foldl min 0).natAbs).flatMap
          fun (k : ℕ) => p.opening.stepRot "omega_inv" (-(k + 1))))
      (("x_pow_of_omega", wd (rotPoint vk x (L.foldl max 0).toNat)) :: V₀) τ₃ =
        .next (A ++ V) τ' ∧
      RotsAt p vk x σ (fun j => -((L.foldl min 0).natAbs : ℤ) ≤ j ∧ j ≤ (L.foldl max 0).toNat)
        τ' := by
    split
    · rename_i hz
      exact ⟨("x_pow_of_omega", _) :: A₀, τ₃, rfl, r₃.mono fun j hj => by omega⟩
    · obtain ⟨V₄, τ₄, e₄, rfl, r₄⟩ := semL_up (C := C) (env := env) (ω := Oracle.ordinary Pc)
        (fun k => toACodeL (p.opening.stepRot "omega_inv" (-((k : ℤ) + 1))))
        (fun k W τ => W = ("x_pow_of_omega", wd (x * vk.domain.omegaInv ^ k)) :: V₀ ∧
          RotsAt p vk x σ (fun j => -(k : ℤ) ≤ j ∧ j ≤ (L.foldl max 0).toNat) τ)
        (L.foldl min 0).natAbs
        (fun k _ W τ ⟨hW, hτ⟩ => by
          subst hW
          obtain ⟨τ', h₁, h₂⟩ := stepRot_sem (C := C) (env := env) (ω := Oracle.ordinary Pc)
            (a := x * vk.domain.omegaInv ^ k) (i := -((k : ℤ) + 1)) (w := "omega_inv") hr
            (by decide)
            (by simp [Holds, V₀, A₀, look_cons] : Holds V₀ "omega_inv" vk.domain.omegaInv)
            (by rw [rotPoint_neg]; ring) hτ
          exact ⟨_, τ', h₁, by rw [rotPoint_neg], h₂.mono fun j hj => by push_cast at hj; omega⟩)
        _ τ₃ ⟨rfl, r₃.mono fun j hj => by omega⟩
      refine ⟨("x_pow_of_omega", wd (x * vk.domain.omegaInv ^ (L.foldl min 0).natAbs)) :: A₀, τ₄,
        ?_, r₄⟩
      rw [toACodeL, semL, toACodeL_flatMap]
      simpa [PCode.toACode, PExpr.toAExpr, ACode.sem, AExpr.eval, vset, look_cons, V₀, A₀] using e₄
  refine ⟨A, τ₄, ?_, fun k hk => r₄.1 k hk ?_, r₄.2⟩
  · rw [OpeningSchedule.rotationsPC, toACodeL_append, toACodeL_append, toACodeL_append,
      toACodeL_flatMap, List.append_assoc, List.append_assoc, semL_append_next _ e₁,
      semL_append_next _ e₂]
    exact (semL_append_next _ e₃).trans e₄
  · obtain ⟨h₁, h₂⟩ := hin (p.opening.distinctRots.getD k 0)
      (getD_lt L 0 hk ▸ List.getElem_mem hk)
    omega

end

end Midfall.Proofs.Algebra.Stages
