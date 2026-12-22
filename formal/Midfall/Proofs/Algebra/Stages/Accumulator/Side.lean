import Midfall.Proofs.Algebra.Stages.Accumulator.Call

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Side: the pieces of one side

## Purpose
The straight-line code around the two sides of `validate_public_accumulator`: the first nine lines,
the pair that is written to the scratch, and the step from the four words in the slot to the side's
product. Layer: algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
* `accV0`, `accV`: the variables at the start of the validator, and after its first nine lines.
* `SideDone`: the slot of a side holds its product, and only the slot and the scratch changed.

## Main statements
* `setup_sem`: the first nine lines.
* `leftPair_sem`, `rightPair_sem`: the block that writes a pair, for the left and the right side.
* `side_call`: **after the load and the pair, the guarded call leaves the side's product**, and
  `out` says whether the side has a value.

## Proof strategy
The two encodings are treated by cases: the scalar is read from the calldata or is 1. The code of
the left block ends with the call, that of the right block with the step of the pair's pointer.
`side_call` puts three facts together: the load wrote the words of `ptWords` or made `out` 0, the
pair is a copy of the slot, and `msm_guarded` reads the pair.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws`, as hypotheses.

## Not covered
The order of the pieces: `Validate.lean`.

## References
`Midfall/Ir/Blocks/Accumulator.lean` (`accSetupPC`, `accLhsMsmPC`, `accRhsPairPC`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc

/-! ### The variables -/

/-- The variables of `validate_public_accumulator` after its first nine lines, for the value `R` of
    `r`, the start `base` of the accumulator in the calldata and `n` words for a point; `o` is the
    value of `out`. -/
def accV (R : U256) (base n : ℕ) (o : U256) : Vars :=
  [("lhs_scalar_ptr", BitVec.ofNat 256 (base + n * 32)),
    ("acc_instance_ptr", BitVec.ofNat 256 base), ("point_words", BitVec.ofNat 256 n),
    ("coord_words", BitVec.ofNat 256 2), ("limbs_per_word", BitVec.ofNat 256 4),
    ("limb_base", BitVec.ofNat 256 (2 ^ 56)), ("n", BitVec.ofNat 256 7),
    ("bits", BitVec.ofNat 256 56), ("success", 1), ("r", R), ("out", o)]

/-- The first variables of the caller of the validator, with its result. -/
def accV0 (R : U256) : Vars := [("success", 1), ("r", R), ("out", 0)]

/-- The first part of the validator is nine lines and the load of the left side. -/
theorem accSetup_eq (A : AccPlan) : accSetupPC A =
    (accSetupPC A).take 9 ++ accLoadPC A "lhs" A.lhs "acc_instance_ptr" := by
  rcases A with ⟨_ | _⟩ <;> rfl

/-- **The first nine lines** compute the sizes and the pointers: 7 limbs of 56 bits, 4 in a word,
    2 words for a coordinate, 4 or 5 words for a point, the first word of the accumulator and the
    word after the left point. `out` starts as `success`, which is 1. Used by `left_sem`. -/
theorem setup_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (σ : Store) (A : AccPlan)
    (hl : A.limbs = 7) (hb : A.limbBits = 56) (R : U256) :
    semL C env ω (toACodeL ((accSetupPC A).take 9)) (accV0 R) σ =
      .next (accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind) 1) σ := by
  have e1 : Op2.eval .shl (BitVec.ofNat 256 56) (BitVec.ofNat 256 1) = BitVec.ofNat 256 (2 ^ 56) :=
    (eval_shl (by decide) 1).trans (by rw [Nat.one_mul])
  have e2 : Op2.eval .div (Op2.eval .add (BitVec.ofNat 256 7) (Op2.eval .sub (BitVec.ofNat 256 4)
      (BitVec.ofNat 256 1))) (BitVec.ofNat 256 4) = BitVec.ofNat 256 2 := coordWords_eval
  obtain ⟨kind, offset, limbs, limbBits, bases, scr, inv, icp, vkp, chp, thp⟩ := A
  simp only at hl hb
  subst hl hb
  cases kind
  all_goals
    simp only [accSetupPC, accLoadPC, List.take_succ_cons, List.take_zero, List.cons_append, accV0]
    line [pd, ph, pn, pv, padd, limbsPerWord, e1, e2, eval_mul, eval_add]
    rfl

/-! ### The pair of a side -/

section Pair
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store}

/-- **The left side's block, up to its call.**

    In words: the block is some lines `B` and the guarded call with the description `io`. `B` binds
    the scalar and writes the pair to the scratch: the slot's four words and the scalar `s`. `io`
    reads the pair and writes the slot. `s` is the calldata word at byte `q` with a scalar, and 1
    for a point pair. `n` is the number of the call. Used by `left_sem`. -/
theorem leftPair_sem (A : AccPlan) (V : Vars) (s : Fr r) (q : ℕ)
    (hq : A.kind = .pointAndScalar → q < 2 ^ 256)
    (hp : A.kind = .pointAndScalar → look V "lhs_scalar_ptr" = some (BitVec.ofNat 256 q) ∧
      wordFrom env.calldata q = wd s) (h1 : A.kind = .pointPair → s = 1) (n : ℕ) :
    ∃ (B : List ACode) (io : CallIO), (accLhsMsmPC A n).toACode =
        .block (B ++ [.ifNZ (av "out") [.callFlag n "out" io]]) ∧
      semL C env ω B V σ = .next (("lhs_scalar", wd s) :: V)
        (pairPut σ A.scratchIx A.lhs.ix (wd s)) ∧
      io.addr = 0x0c ∧ io.inR = "inv" ∧ io.inI = A.scratchIx ∧ io.inW = 5 ∧ io.outR = "data" ∧
        io.outI = A.lhs.ix ∧ io.outW = 4 := by
  obtain ⟨kind, offset, limbs, limbBits, bases, scr, inv, icp, vkp, chp, thp⟩ := A
  cases kind with
  | pointPair =>
      obtain rfl := h1 rfl
      refine ⟨_ :: _ :: _ :: [], _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [wd_one]
      rfl
  | pointAndScalar =>
      obtain ⟨h2, h3⟩ := hp rfl
      refine ⟨_ :: _ :: _ :: _ :: [], _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have e : (ACode.letE "lhs_scalar" (.cd (av "lhs_scalar_ptr"))).sem C env ω V σ =
          .next (("lhs_scalar", wd s) :: V) σ := by
        rw [ACode.sem, AExpr.eval, AExpr.eval, h2, Option.getD_some, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (hq rfl), h3]
      exact (semL_cons_next _ e).trans rfl

/-- **The right side's block**: it writes the pair to the scratch, as the left one, and moves
    `acc_pair_ptr` by the 160 bytes of a pair. Its call comes later. Used by `right_sem`. -/
theorem rightPair_sem (A : AccPlan) (V : Vars) (s : Fr r) (q : ℕ)
    (hq : A.kind = .pointAndScalar → q < 2 ^ 256)
    (hp : A.kind = .pointAndScalar → look V "rhs_scalar_ptr" = some (BitVec.ofNat 256 q) ∧
      wordFrom env.calldata q = wd s) (h1 : A.kind = .pointPair → s = 1) (sp : ℕ) :
    (accRhsPairPC A).toACode.sem C env ω (("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) σ =
      .next (("acc_pair_ptr", BitVec.ofNat 256 (sp + 0xa0)) :: V)
        (pairPut σ A.scratchIx A.rhs.ix (wd s)) := by
  have ha : ∀ τ, semL C env ω [nextPairPC.toACode]
      (("rhs_scalar", wd s) :: ("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) τ =
      .next (("rhs_scalar", wd s) :: ("acc_pair_ptr", BitVec.ofNat 256 (sp + 0xa0)) :: V) τ := by
    intro τ
    line [nextPairPC, padd, pv, ph, eval_add]
  have hs : ∀ (B : List ACode), semL C env ω B (("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) σ =
      .next (("rhs_scalar", wd s) :: ("acc_pair_ptr", BitVec.ofNat 256 sp) :: V)
        (pairPut σ A.scratchIx A.rhs.ix (wd s)) →
      (ACode.block (B ++ [nextPairPC.toACode])).sem C env ω
        (("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) σ =
      .next (("acc_pair_ptr", BitVec.ofNat 256 (sp + 0xa0)) :: V)
        (pairPut σ A.scratchIx A.rhs.ix (wd s)) := by
    intro B hB
    rw [ACode.sem, semL_append_next _ hB, ha, blockRes_next]
    exact congrArg (fun W => Res.next W _)
      (restoreV_own (("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) [("rhs_scalar", wd s)] _ rfl)
  obtain ⟨kind, offset, limbs, limbBits, bases, scr, inv, icp, vkp, chp, thp⟩ := A
  cases kind with
  | pointPair =>
      obtain rfl := h1 rfl
      refine hs (_ :: _ :: _ :: []) ?_
      rw [wd_one]
      rfl
  | pointAndScalar =>
      obtain ⟨h2, h3⟩ := hp rfl
      refine hs (_ :: _ :: _ :: _ :: []) ?_
      have e : (ACode.letE "rhs_scalar" (.cd (av "rhs_scalar_ptr"))).sem C env ω
          (("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) σ =
          .next (("rhs_scalar", wd s) :: ("acc_pair_ptr", BitVec.ofNat 256 sp) :: V) σ := by
        rw [ACode.sem, AExpr.eval, AExpr.eval, look_cons, ite_eq_right (by decide), h2,
          Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hq rfl), h3]
      exact (semL_cons_next _ e).trans rfl

end Pair

/-! ### The multiplication of a side -/

section Mult
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The slots of a side hold its product**, and nothing else changed but the scratch. -/
def SideDone (g1 : G1Codec G₁) (a i : ℕ) (σ σ' : Store) (S : G₁ × Fr r) : Prop :=
  RepPt g1 "data" i (gsmul S.2 S.1) σ' ∧
    ∀ k, (∀ j < 4, k ≠ .mem "data" (i + j)) → (∀ j < 5, k ≠ .mem "inv" (a + j)) → σ' k = σ k

/-- **From the words in the slot to the product of the side.**

    In words: the load took the store `σ₀` to `σ₁`. It changed the slot `data[i …]` only, which
    holds the decoded words if the side decodes (`hfr`, `hv`). The pair is written at `inv[a …]`.
    `out` is `o` and "the side decodes". Then the guarded call ends normally, and `out` is `o` and
    "the side has a value" (`sideT`): the words decode *and* are a point of the group. If `o` holds
    and the side is `S`, the slot holds the product and nothing else changed (`SideDone`).

    `o` is what `out` was before the side: 1 for the left side, the left side's result for the right
    one. Used by `left_sem`, `right_sem`. -/
theorem side_call (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) {σ₀ σ₁ : Store} {i : ℕ} {kind : AccKind}
    {inst : Array (Fr r)} {q : ℕ}
    (hfr : ∀ k, (∀ j < 4, k ≠ .mem "data" (i + j)) → σ₁ k = σ₀ k)
    (hv : ∀ v, ptWords kind (fun j => accWord inst (q + j)) = some v →
      ∀ j < 4, σ₁ (.mem "data" (i + j)) = v j)
    (site a : ℕ) (io : CallIO) (hio : io.addr = 0x0c ∧ io.inR = "inv" ∧ io.inI = a ∧ io.inW = 5 ∧
      io.outR = "data" ∧ io.outI = i ∧ io.outW = 4) (V : Vars) (o : Bool)
    (hout : look V "out" =
      some (b2w (o && (ptWords kind (fun j => accWord inst (q + j))).isSome))) :
    ∃ σ', (ACode.ifNZ (av "out") [.callFlag site "out" io]).sem C env (.ordinary Pc) V
        (pairPut σ₁ a i (wd (sideScalar kind inst q))) =
        .next (vset V "out" (b2w (o && (sideT g1 kind inst q).isSome))) σ' ∧
      (o = true → ∀ S, sideT g1 kind inst q = some S → SideDone g1 a i σ₀ σ' S) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hio
  let ws : ℕ → U256 := fun j => σ₁ (.mem "data" (i + j))
  obtain ⟨σ', e1, e2⟩ := msm_guarded hP hH hc C env V (pairPut σ₁ a i (wd (sideScalar kind inst q)))
    site io h1 h4 h7 ws (sideScalar kind inst q)
    (fun j hj => by rw [h2, h3]; exact pairPut_point σ₁ a i _ hj)
    (by rw [h2, h3]; exact pairPut_scalar σ₁ a i _) _ hout
  have hb := ptWords_bind hc kind inst q
  refine ⟨σ', ?_, ?_⟩
  · rw [e1]
    congr 3
    rw [← hb]
    cases hw : ptWords kind (fun j => accWord inst (q + j)) with
    | none => simp
    | some v =>
        rw [ptAt_congr (g1 := g1) (hv v hw)]
        simp
  · intro ho S hS
    rw [← hb] at hS
    cases hw : ptWords kind (fun j => accWord inst (q + j)) with
    | none => rw [hw] at hS; cases hS
    | some v =>
        rw [hw, Option.bind_some] at hS
        obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp hS
        obtain ⟨f1, f2⟩ := e2 (by rw [ho, hw]; rfl) Q (by
          rw [ptAt_congr (g1 := g1) (hv v hw)]; exact hQ)
        rw [h5, h6] at f1 f2
        exact ⟨f1, fun k k1 k2 => (f2 k k1).trans ((pairPut_other _ _ _ _ k k2).trans (hfr k k1))⟩

end Mult

end Midfall.Proofs.Algebra.Stages
