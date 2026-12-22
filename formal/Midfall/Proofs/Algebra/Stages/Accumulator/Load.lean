import Midfall.Proofs.Algebra.Stages.Accumulator.Point

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Load: one side is decoded into its slot

## Purpose
The call of `load_acc_point` for a side, and the line `out := and(out, ok)` after it.
Layer: algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
* `ptV`: the parameters of the helper. `SideCd`: the words of a side in the calldata.
* `zeroA`: the lines that store the identity.
* `ptLen`: 4 words for a point, 5 with its flag. `ptWords`: the four words that the decoder leaves.

## Main statements
* `pointPair_sem`, `pointFlag_sem`: the body of the helper, in the two encodings.
* `accLoad_core`: the call and the line after it, as one equation, for both encodings.

## Proof strategy
The body of the helper is `core_sem` (`Point.lean`). With a flag it stands behind two tests: the
flag 1 stores four zero words, any other flag runs the core, and `ok` contains `flag < 2`. The call
goes through `call_next`, and `out` is 0 or 1, so the `and` keeps it or makes it 0.

`accLoad_core` asks only for the words that the encoding has.

## Assumptions
None.

## Not covered
That the four words are a point of the group: `Msm.lean`.

## References
Template `templates/partials/verifier/AccumulatorHelpers.yul` (`load_acc_point`,
`validate_public_accumulator`); `Midfall/Ir/Blocks/Accumulator.lean` (`accPointPF`, `accLoadPC`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc
open Midfall.Reference (accCoord)

/-- The five parameters of `load_acc_point`, for a point at byte `s` of the calldata. -/
def ptV (dst : U256) (s : ℕ) : Vars :=
  [("dst", dst), ("src", BitVec.ofNat 256 s), ("bits", 56), ("n", 7),
    ("base", BitVec.ofNat 256 (2 ^ 56))]

/-- `⌈7 / 4⌉ = 2` words for a coordinate, as the code computes it. -/
theorem coordWords_eval : Op2.eval .div (Op2.eval .add 7 (Op2.eval .sub (BitVec.ofNat 256 4)
    (BitVec.ofNat 256 1))) (BitVec.ofNat 256 4) = BitVec.ofNat 256 2 := by decide

/-- The words of a side in the calldata: word `j` at byte `s + 32 j` is `w j`. -/
def SideCd (env : ExecEnv) (s n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ j < n, w j < 2 ^ 256 ∧ wordFrom env.calldata (s + 32 * j) = BitVec.ofNat 256 (w j)

/-- **The body of `load_acc_point` without a flag** (point pair).

    Its result `ok` says whether `pointWords none` has a value on the four words at byte `s`. Then
    the slot `data[i …]` holds that value. Used by `accLoad_core`. -/
theorem pointPair_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store}
    (hF : ∀ f ∈ accDecodersPF .pointPair 7 0, C.F.lookup f.name = some (PFn.sig f).2 ∨
      f.name = "load_acc_point") (i : ℕ) (dst : U256) (s : ℕ) (hs : s + 128 < 2 ^ 256) (w : ℕ → ℕ)
    (hw : SideCd env s 4 w) :
    ∃ D ws, semL C env ω (toACodeL (accPointPF .pointPair 7 i).body) (ptV dst s ++ [("ok", 0)]) σ =
        .next (D ++ (ptV dst s ++ [("ok", b2w (pointWords none (w 0) (w 1) (w 2) (w 3)).isSome)]))
          (pointStore σ i ws) ∧
      ∀ v, pointWords none (w 0) (w 1) (w 2) (w 3) = some v → ∀ j < 4, ws j = v j := by
  obtain ⟨D, ws, h1, h2⟩ := core_sem (C := C) (env := env) (ω := ω) (σ := σ)
    (V := ("coord_words", BitVec.ofNat 256 2) :: ("limbs_per_word", 4) ::
      (ptV dst s ++ [("ok", 0)]))
    hF i (.op2 .and (av "x_ok") (av "y_ok")) true s (w 0) (w 1) (w 2) (w 3)
    (fun x y _ _ _ _ => by simp [AExpr.eval, look_cons, and_b2w]) rfl (by omega) rfl rfl rfl rfl rfl
    (by simp [ptV]) (hw 0 (by omega)).1 (hw 1 (by omega)).1 (hw 2 (by omega)).1 (hw 3 (by omega)).1
    (hw 0 (by omega)).2 (hw 1 (by omega)).2 (hw 2 (by omega)).2 (hw 3 (by omega)).2
  rw [← pointWords_coords (.inl rfl)] at h1 h2
  refine ⟨D ++ [("coord_words", BitVec.ofNat 256 2), ("limbs_per_word", 4)], ws, ?_, h2⟩
  have hcode : toACodeL (accPointPF .pointPair 7 i).body =
      [.letE "limbs_per_word" (al 4), .letE "coord_words" (.op2 .div (.op2 .add (av "n")
        (.op2 .sub (av "limbs_per_word") (al 1))) (av "limbs_per_word"))] ++
        coreA .pointPair i (.op2 .and (av "x_ok") (av "y_ok")) := rfl
  rw [hcode, semL_append_next (V' := ("coord_words", BitVec.ofNat 256 2) :: ("limbs_per_word", 4) ::
    (ptV dst s ++ [("ok", 0)])) (σ' := σ) _ ?_, h1, List.append_assoc]
  · rfl
  · simp only [ptV, List.cons_append, List.nil_append]
    line [coordWords_eval]
    rfl

/-- The lines of `load_acc_point` that store the identity. -/
def zeroA (i : ℕ) : List ACode :=
  [.store (av "dst") "data" i (al 0), .store (.op2 .add (av "dst") (al 0x20)) "data" (i + 1) (al 0),
    .store (.op2 .add (av "dst") (al 0x40)) "data" (i + 2) (al 0),
    .store (.op2 .add (av "dst") (al 0x60)) "data" (i + 3) (al 0)]

/-- **The body of `load_acc_point` with a flag** (point and scalar).

    As `pointPair_sem`, for the four words and the flag `w 4`. The second result `is_id` is some
    word `id`: the validator only drops it. With the flag 1 the coordinates are not read and the
    slot is four zero words. With a flag above 1 the core runs, and `ok` is 0 whatever it finds.
    Used by `accLoad_core`. -/
theorem pointFlag_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store}
    (hF : ∀ f ∈ accDecodersPF .pointAndScalar 7 0, C.F.lookup f.name = some (PFn.sig f).2 ∨
      f.name = "load_acc_point") (i : ℕ) (dst : U256) (s : ℕ) (hs : s + 160 < 2 ^ 256) (w : ℕ → ℕ)
    (hw : SideCd env s 5 w) :
    ∃ D ws, ∃ id : U256, semL C env ω (toACodeL (accPointPF .pointAndScalar 7 i).body)
        (ptV dst s ++ [("ok", 0), ("is_id", 0)]) σ =
        .next (D ++ (ptV dst s ++
          [("ok", b2w (pointWords (some (w 4)) (w 0) (w 1) (w 2) (w 3)).isSome), ("is_id", id)]))
          (pointStore σ i ws) ∧
      ∀ v, pointWords (some (w 4)) (w 0) (w 1) (w 2) (w 3) = some v → ∀ j < 4, ws j = v j := by
  obtain ⟨h4, h4'⟩ := hw 4 (by omega)
  let W : U256 → U256 → Vars := fun ok id => ("flag", BitVec.ofNat 256 (w 4)) ::
    ("coord_words", BitVec.ofNat 256 2) :: ("limbs_per_word", 4) ::
      (ptV dst s ++ [("ok", ok), ("is_id", id)])
  have hcode : toACodeL (accPointPF .pointAndScalar 7 i).body =
      [.letE "limbs_per_word" (al 4), .letE "coord_words" (.op2 .div (.op2 .add (av "n")
        (.op2 .sub (av "limbs_per_word") (al 1))) (av "limbs_per_word")),
       .letE "flag" (.cd (.op2 .add (av "src")
         (.op2 .mul (.op2 .mul (al 2) (av "coord_words")) (al 0x20)))),
       .assign "ok" (.op2 .lt (av "flag") (al 2)), .assign "is_id" (.op2 .eq (av "flag") (al 1))] ++
      [.ifNZ (av "is_id") (zeroA i), .ifNZ (.op1 .iszero (av "is_id")) (coreA .pointAndScalar i
        (.op2 .and (av "ok") (.op2 .and (av "x_ok") (av "y_ok"))))] := rfl
  have hhead : semL C env ω [.letE "limbs_per_word" (al 4), .letE "coord_words"
        (.op2 .div (.op2 .add (av "n") (.op2 .sub (av "limbs_per_word") (al 1)))
          (av "limbs_per_word")),
      .letE "flag" (.cd (.op2 .add (av "src")
         (.op2 .mul (.op2 .mul (al 2) (av "coord_words")) (al 0x20)))),
      .assign "ok" (.op2 .lt (av "flag") (al 2)), .assign "is_id" (.op2 .eq (av "flag") (al 1))]
      (ptV dst s ++ [("ok", 0), ("is_id", 0)]) σ =
      .next (W (b2w (decide (w 4 < 2))) (b2w (decide (w 4 = 1)))) σ := by
    have e1 : wordFrom env.calldata (BitVec.ofNat 256 (s + 2 * 2 * 0x20)).toNat =
        BitVec.ofNat 256 (w 4) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h4'
    have e2 := eval_lt h4 (b := 2) (by decide)
    have e3 := eval_eq h4 (b := 1) (by decide)
    simp only [ptV, List.cons_append, List.nil_append]
    line [coordWords_eval, eval_mul, eval_add, e1, e2, e3]
    rfl
  rw [hcode]
  by_cases h1 : w 4 = 1
  · refine ⟨[("flag", BitVec.ofNat 256 (w 4)), ("coord_words", BitVec.ofNat 256 2),
      ("limbs_per_word", 4)], fun _ => 0, 1, (semL_append_next _ hhead).trans ?_, ?_⟩
    · rw [h1, pointWords, ite_eq_left rfl, show b2w (decide (1 = 1)) = 1 from rfl]
      simp only [W, h1, ptV, zeroA, List.cons_append, List.nil_append]
      lineB [show ((1 : U256) = 0) = False from
        eq_false (by decide), ne_eq, not_false_iff, not_true_eq_false,
        show Op1.eval .iszero (1 : U256) = 0 from rfl]
      rfl
    · intro v hv j _
      rw [h1, pointWords, ite_eq_left rfl] at hv
      cases hv; rfl
  · obtain ⟨D, ws, h2, h3⟩ := core_sem (C := C) (env := env) (ω := ω) (σ := σ)
      (V := W (b2w (decide (w 4 < 2))) (b2w (decide (w 4 = 1)))) hF i
      (.op2 .and (av "ok") (.op2 .and (av "x_ok") (av "y_ok"))) (decide (w 4 < 2)) s
      (w 0) (w 1) (w 2) (w 3)
      (fun x y _ _ _ _ => by simp [W, ptV, AExpr.eval, look_cons, and_b2w]) rfl (by omega) rfl rfl
      rfl rfl rfl (by simp [W, ptV]) (hw 0 (by omega)).1 (hw 1 (by omega)).1 (hw 2 (by omega)).1
      (hw 3 (by omega)).1 (hw 0 (by omega)).2 (hw 1 (by omega)).2 (hw 2 (by omega)).2
      (hw 3 (by omega)).2
    have hpw : ∀ v, pointWords (some (w 4)) (w 0) (w 1) (w 2) (w 3) = some v →
        coordWords4 (accCoord (w 0) (w 1)) (accCoord (w 2) (w 3)) = some v := by
      intro v hv
      by_cases h4 : w 4 = 0
      · rwa [h4, pointWords_coords (.inr rfl)] at hv
      · rw [pointWords, ite_eq_right (by simp [h1]), ite_eq_right (by simp [h4])] at hv
        cases hv
    have hm : (decide (w 4 < 2) && (coordWords4 (accCoord (w 0) (w 1))
        (accCoord (w 2) (w 3))).isSome) =
        (pointWords (some (w 4)) (w 0) (w 1) (w 2) (w 3)).isSome := by
      by_cases h4 : w 4 = 0
      · rw [h4, pointWords_coords (.inr rfl)]; rfl
      · rw [pointWords, ite_eq_right (by simp [h1]), ite_eq_right (by simp [h4]),
          decide_eq_false (by omega)]
        rfl
    rw [hm] at h2
    refine ⟨[("flag", BitVec.ofNat 256 (w 4)), ("coord_words", BitVec.ofNat 256 2),
      ("limbs_per_word", 4)], ws, 0, (semL_append_next _ hhead).trans ?_,
      fun v hv => h3 v (hpw v hv)⟩
    rw [decide_eq_false h1] at h2 ⊢
    have h5 : (ACode.ifNZ (av "is_id") (zeroA i)).sem C env ω (W (b2w (decide (w 4 < 2)))
        (b2w false)) σ = .next (W (b2w (decide (w 4 < 2))) (b2w false)) σ := by
      rw [ACode.sem]
      exact ite_eq_right (by simp [W, ptV, AExpr.eval, look_cons, b2w])
    refine (semL_cons_next _ h5).trans ((semL_single _ _ _).trans ?_)
    rw [ACode.sem, ite_eq_left (by
      show Op1.eval .iszero (b2w false) ≠ 0
      decide), h2, blockRes_next, restoreV_own _ _ _ (vset_length _ _ _)]
    rfl

/-! ### The call for one side -/

/-- A flag that is 0 or 1, joined with a truth value. -/
theorem and_flag {u : U256} (h : u = 0 ∨ u = 1) (b : Bool) :
    Op2.eval .and u (b2w b) = if b then u else 0 := by
  rcases h with rfl | rfl <;> cases b <;> decide

/-- The words of a point in the calldata: its flag is a word only with a scalar. -/
def ptLen : AccKind → ℕ
  | .pointPair => 4
  | .pointAndScalar => 5

/-- The four words that the decoder leaves for the calldata words `w`, in the encoding `kind`. -/
def ptWords (kind : AccKind) (w : ℕ → ℕ) : Option (ℕ → U256) :=
  pointWords (match kind with | .pointPair => none | .pointAndScalar => some (w 4))
    (w 0) (w 1) (w 2) (w 3)

/-- **One side's call and the line after it, for both encodings.**

    In words: the calldata has the words `w` of the side from byte `s` on, `out` is 0 or 1, and the
    variables have the source, the sizes and the base. The lines end normally. In front there are
    new variables with the names given. `out` is kept if `ptWords` has a value, else it is 0. The
    store changes in the four words of the slot only, and they are the value of `ptWords`.

    `hname`: the side's names are not `out`. Used by `left_sem` and `right_sem`. -/
theorem accLoad_core (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (A : AccPlan)
    (hF : ∀ f ∈ accHelpersPF (some A), C.F.lookup f.name = some (PFn.sig f).2)
    (hl : A.limbs = 7) (side : String) (slot : G1Slot) (src : String) (s : ℕ) (w : ℕ → ℕ)
    (out : U256) (ho : out = 0 ∨ out = 1) (hout : look V "out" = some out)
    (hsrc : look V src = some (BitVec.ofNat 256 s)) (hs : s + 32 * ptLen A.kind < 2 ^ 256)
    (hbits : look V "bits" = some 56) (hn : look V "n" = some 7)
    (hB : look V "limb_base" = some (BitVec.ofNat 256 (2 ^ 56)))
    (hname : side ++ "_ok" ≠ "out" ∧ side ++ "_is_id" ≠ "out")
    (hw : SideCd env s (ptLen A.kind) w) :
    ∃ (D : Vars) (σ' : Store),
      D.map Prod.fst = (match A.kind with
        | .pointPair => [side ++ "_ok"]
        | .pointAndScalar => [side ++ "_ok", side ++ "_is_id"]) ∧
      (∀ k, (∀ j < 4, k ≠ .mem "data" (slot.ix + j)) → σ' k = σ k) ∧
      semL C env ω (toACodeL (accLoadPC A side slot src)) V σ =
        .next (D ++ if (ptWords A.kind w).isSome then V else vset V "out" 0) σ' ∧
      ∀ v, ptWords A.kind w = some v → ∀ j < 4, σ' (.mem "data" (slot.ix + j)) = v j := by
  have hdec : ∀ f ∈ accDecodersPF A.kind 7 0, C.F.lookup f.name = some (PFn.sig f).2 ∨
      f.name = "load_acc_point" := by
    intro f hf
    by_cases hf' : f = accPointPF A.kind 7 0
    · exact .inr (by rw [hf']; cases A.kind <;> rfl)
    · refine .inl (hF f (List.mem_append_left _ ?_))
      rw [hl]
      simp only [accDecodersPF, List.mem_cons, List.not_mem_nil, or_false, hf'] at hf ⊢
      tauto
  have hpt := hF (accPointPF A.kind 7 A.lhs.ix) (List.mem_append_left _ (by
    rw [hl]; simp [accDecodersPF]))
  have ha : [slot.e.toAExpr, av src, av "bits", av "n", av "limb_base"].map (AExpr.eval env V σ) =
      (ptV (BitVec.ofNat 256 slot.addr) s).map Prod.snd := by
    simp only [List.map_cons, List.map_nil, AExpr.eval, hsrc, hbits, hn, hB, Option.getD_some]
    rfl
  -- the second line, after a call that has put `D` in front with the flag `b`
  have hass : ∀ (D : Vars) (b : Bool), look D "out" = none → look D (side ++ "_ok") = some (b2w b) →
      ∀ τ, semL C env ω [.assign "out" (.op2 .and (av "out") (av (side ++ "_ok")))] (D ++ V) τ =
        .next (D ++ if b then V else vset V "out" 0) τ := by
    intro D b h1 h2 τ
    have e1 : look (D ++ V) "out" = some out := by rw [look_append, h1, hout]; rfl
    have e2 : look (D ++ V) (side ++ "_ok") = some (b2w b) := by rw [look_append, h2]; rfl
    rw [semL_single, ACode.sem, AExpr.eval, AExpr.eval, AExpr.eval, e1, e2, Option.getD_some,
      Option.getD_some, and_flag ho, vset_outer _ _ h1]
    cases b
    · rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl, vset_self _ _ _ hout]
  obtain ⟨kind, offset, limbs, limbBits, bases, scr, inv, icp, vkp, chp, thp⟩ := A
  simp only at hl
  subst hl
  cases kind with
  | pointPair =>
      obtain ⟨D, ws, h1, h2⟩ := pointPair_sem (C := C) (env := env) (ω := ω) (σ := σ) hdec slot.ix
        (BitVec.ofNat 256 slot.addr) s hs w hw
      have hc := call_next (d := true) (xs := [side ++ "_ok"]) (V := V) hpt
        ((congrArg (fun vs => semL C env ω _ (fnEnv _ vs) σ) ha).trans h1) rfl
      have hs2 := hass [(side ++ "_ok", b2w (pointWords none (w 0) (w 1) (w 2) (w 3)).isSome)] _
        (by rw [look_cons, ite_eq_right hname.1]; rfl) (by rw [look_cons, ite_eq_left rfl])
        (pointStore σ slot.ix ws)
      have hall := (semL_cons_next _ hc).trans hs2
      refine ⟨[(side ++ "_ok", b2w (pointWords none (w 0) (w 1) (w 2) (w 3)).isSome)], _, rfl,
        fun k hk => pointStore_other σ slot.ix ws k hk, ?_⟩
      exact ⟨hall, fun v hv j hj => (pointStore_at σ slot.ix ws j hj).trans (h2 v hv j hj)⟩
  | pointAndScalar =>
      obtain ⟨D, ws, id, h1, h2⟩ := pointFlag_sem (C := C) (env := env) (ω := ω) (σ := σ) hdec
        slot.ix (BitVec.ofNat 256 slot.addr) s hs w hw
      have hc := call_next (d := true) (xs := [side ++ "_ok", side ++ "_is_id"]) (V := V) hpt
        ((congrArg (fun vs => semL C env ω _ (fnEnv _ vs) σ) ha).trans h1) rfl
      have hs2 := hass [(side ++ "_ok", b2w (pointWords (some (w 4)) (w 0) (w 1) (w 2)
          (w 3)).isSome), (side ++ "_is_id", id)] _
        (by rw [look_cons, ite_eq_right hname.1, look_cons, ite_eq_right hname.2]; rfl)
        (by rw [look_cons, ite_eq_left rfl]) (pointStore σ slot.ix ws)
      have hall := (semL_cons_next _ hc).trans hs2
      refine ⟨[(side ++ "_ok", b2w (pointWords (some (w 4)) (w 0) (w 1) (w 2) (w 3)).isSome),
        (side ++ "_is_id", id)], _, rfl, fun k hk => pointStore_other σ slot.ix ws k hk, ?_⟩
      exact ⟨hall, fun v hv j hj => (pointStore_at σ slot.ix ws j hj).trans (h2 v hv j hj)⟩

end Midfall.Proofs.Algebra.Stages
