import Midfall.Proofs.Algebra.Stages.Accumulator.Side

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Validate: the two sides of the validator

## Purpose
The body of `validate_public_accumulator` in two parts, one for each side of the accumulator. Layer:
algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
* `SideNames`: a list of variables with no name but the two of a side.
* `AccCd`: the accumulator's public inputs are in the calldata.
* `rhsPtrs`: the pointers of the right side.

## Main statements
* `AccCd.side`, `AccCd.scalar`, `AccCd.fits`: the words of a side, its scalar, its bounds.
* `left_sem`: **the validator up to the left side's multiplication.**
* `right_sem`: **the rest of the validator**, without a tail.

## Proof strategy
Each part is: load (`accLoad_core`), pair (`leftPair_sem`, `rightPair_sem`), call (`side_call`). The
variables in front of the list are known by their names only, which is enough for the reads.

On the right side the length of the input, `acc_msm_len`, is computed: 160 without a tail, so the
test on it passes.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws`, as hypotheses.

## Not covered
A tail (`A.tail = []` is a hypothesis of `right_sem`).

## References
Template `templates/partials/verifier/AccumulatorHelpers.yul` (`validate_public_accumulator`);
`Midfall/Ir/Blocks/Accumulator.lean` (`accValidatePF`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc

/-! ### Variables in front -/

/-- The list `D` has no name but the two of a side's call. -/
def SideNames (side : String) (D : Vars) : Prop :=
  ∀ x, x ≠ side ++ "_ok" → x ≠ side ++ "_is_id" → look D x = none

/-- The names that `accLoad_core` gives are the two of the side. -/
theorem sideNames_of_map {side : String} {D : Vars} {kind : AccKind}
    (h : D.map Prod.fst = (match kind with
      | .pointPair => [side ++ "_ok"]
      | .pointAndScalar => [side ++ "_ok", side ++ "_is_id"])) : SideNames side D := by
  intro x h1 h2
  have h3 : ∀ q ∈ D, q.1 ≠ x := by
    intro q hq
    have h4 : q.1 ∈ D.map Prod.fst := List.mem_map_of_mem hq
    rw [h] at h4
    cases kind <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    · rcases h4 with h4 | h4 <;> rw [h4] <;> exact Ne.symm ‹_›
    · rw [h4]; exact Ne.symm h1
  clear h
  induction D with
  | nil => rfl
  | cons p D ih =>
      obtain ⟨y, w⟩ := p
      rw [look_cons, ite_eq_right (h3 (y, w) (List.mem_cons_self ..))]
      exact ih fun q hq => h3 q (List.mem_cons_of_mem _ hq)

/-- A name that is not in the list in front is read behind it. -/
theorem look_front {D V : Vars} {x : String} (h : look D x = none) :
    look (D ++ V) x = look V x := by
  rw [look_append, h]; rfl

/-- A truth value is the word 0 or the word 1. -/
theorem b2w_flag (o : Bool) : b2w o = 0 ∨ b2w o = 1 := by
  cases o
  · exact .inl rfl
  · exact .inr rfl

/-- `out` keeps its value or becomes 0. -/
theorem out_if {V : Vars} {o : Bool} (h : look V "out" = some (b2w o)) (b : Bool) :
    (if b then V else vset V "out" 0) = vset V "out" (b2w (o && b)) := by
  cases b with
  | false => rw [Bool.and_false]; rfl
  | true => rw [Bool.and_true, vset_self _ _ _ h]; rfl

/-! ### The words in the calldata -/

/-- **The accumulator's public inputs are in the calldata**, from byte
    `INSTANCE_CPTR + 32 · offset` on: both sides, with no address above `2^256`. -/
structure AccCd (env : ExecEnv) (A : AccPlan) (inst : Array (Fr r)) : Prop where
  /-- The last word ends below `2^256`. -/
  bound : A.instanceCptr + 32 * (A.offset + 2 * sideLen A.kind) < 2 ^ 256
  /-- The words. -/
  word : ∀ j < 2 * sideLen A.kind,
    wordFrom env.calldata (A.instanceCptr + 32 * (A.offset + j)) = wd (inst.getD (A.offset + j) 0)

/-- The words of a point, for the side at word `d` of the accumulator. -/
theorem AccCd.side {env : ExecEnv} {A : AccPlan} {inst : Array (Fr r)} (h : AccCd env A inst)
    {d : ℕ} (hd : d = 0 ∨ d = sideLen A.kind) :
    SideCd env (A.instanceCptr + 32 * (A.offset + d)) (ptLen A.kind)
      fun j => accWord inst (A.offset + d + j) := by
  intro j hj
  refine ⟨Nat.lt_trans (ZMod.val_lt _) (by decide), ?_⟩
  have h1 := h.word (d + j) (by
    cases hk : A.kind <;> rw [hk] at hj hd <;> simp only [ptLen, sideLen] at hj hd ⊢ <;> omega)
  rw [show A.instanceCptr + 32 * (A.offset + d) + 32 * j =
    A.instanceCptr + 32 * (A.offset + (d + j)) by omega, h1, ← Nat.add_assoc]
  rfl

/-- The scalar of the side at word `d`. -/
theorem AccCd.scalar {env : ExecEnv} {A : AccPlan} {inst : Array (Fr r)} (h : AccCd env A inst)
    {d : ℕ} (hd : d = 0 ∨ d = sideLen A.kind) (hk : A.kind = .pointAndScalar) :
    wordFrom env.calldata (A.instanceCptr + 32 * (A.offset + d) + 160) =
      wd (sideScalar A.kind inst (A.offset + d)) := by
  have h1 := h.word (d + 5) (by rw [hk] at hd ⊢; simp only [sideLen] at hd ⊢; omega)
  rw [show A.instanceCptr + 32 * (A.offset + d) + 160 = A.instanceCptr + 32 * (A.offset + (d + 5))
    by omega, h1, hk, ← Nat.add_assoc]
  rfl

/-- The point of the side at word `d` ends below `2^256`. -/
theorem AccCd.fits {env : ExecEnv} {A : AccPlan} {inst : Array (Fr r)} (h : AccCd env A inst)
    {d : ℕ} (hd : d = 0 ∨ d = sideLen A.kind) :
    A.instanceCptr + 32 * (A.offset + d) + 32 * ptLen A.kind < 2 ^ 256 := by
  have h1 : ptLen A.kind ≤ sideLen A.kind := by cases A.kind <;> decide
  exact Nat.lt_of_le_of_lt (by omega) h.bound

/-- The scalar's address is below `2^256`. -/
theorem AccCd.fits' {env : ExecEnv} {A : AccPlan} {inst : Array (Fr r)} (h : AccCd env A inst)
    {d : ℕ} (hd : d = 0 ∨ d = sideLen A.kind) (hk : A.kind = .pointAndScalar) :
    A.instanceCptr + 32 * (A.offset + d) + 160 < 2 ^ 256 := by
  have h1 := h.fits hd
  rwa [hk] at h1

/-- `out` is the last variable of the list. -/
theorem accV_out (R : U256) (b n : ℕ) (o v : U256) : vset (accV R b n o) "out" v = accV R b n v :=
  rfl

/-! ### The left side -/

section Sides
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The validator up to the left side's multiplication.**

    In words: from the start of the validator, with `success = 1`, the code ends normally. `out` is
    1 if the left side has a value (`sideT`: its words decode and are a point), else 0. If the value
    is `S`, `ACC_LHS_MPTR` holds the product and only it and the scratch changed. The variables are
    `acc_scratch`, those of the call, and `accV`.

    `R` is the value of `r`, which the code only passes on. `n` is the number of the call. Used by
    `validate_sem`. -/
theorem left_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (σ : Store) (A : AccPlan)
    (hF : ∀ f ∈ accHelpersPF (some A), C.F.lookup f.name = some (PFn.sig f).2)
    (hl : A.limbs = 7) (hb : A.limbBits = 56) (inst : Array (Fr r)) (hcd : AccCd env A inst)
    (R : U256) (n : ℕ) :
    ∃ D σ', semL C env (.ordinary Pc) (toACodeL (accSetupPC A) ++
        [.letE "acc_scratch" (al A.scratchPtr), (accLhsMsmPC A n).toACode]) (accV0 R) σ =
        .next (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++
          accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind)
            (b2w (sideT g1 A.kind inst A.offset).isSome))) σ' ∧
      SideNames "lhs" D ∧
      ∀ S, sideT g1 A.kind inst A.offset = some S → SideDone g1 A.scratchIx A.lhs.ix σ σ' S := by
  have hs := hcd.side (d := 0) (.inl rfl)
  rw [Nat.add_zero] at hs
  obtain ⟨D, σ₁, hD, hfr, h1, h2⟩ := accLoad_core C env (.ordinary Pc)
    (accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind) 1) σ A hF hl "lhs" A.lhs
    "acc_instance_ptr" (A.instanceCptr + 32 * A.offset) _ 1 (.inr rfl) rfl rfl
    (hcd.fits (.inl rfl)) rfl rfl rfl (by decide) hs
  have hD' := sideNames_of_map hD
  rw [out_if (V := accV R _ _ 1) (o := true) rfl, accV_out] at h1
  -- the pair
  have hout : ∀ v, look (D ++ accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind) v) "out" =
      some v := fun v => look_front (hD' "out" (by decide) (by decide))
  obtain ⟨B, io, hcode, hB, hio⟩ := leftPair_sem (C := C) (env := env) (ω := .ordinary Pc)
    (σ := σ₁) A (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++
      accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind)
        (b2w (true && (ptWords A.kind fun j => accWord inst (A.offset + j)).isSome))))
    (sideScalar A.kind inst A.offset) (A.instanceCptr + 32 * A.offset + 160)
    (hcd.fits' (.inl rfl))
    (fun hk => ⟨by
      rw [look_cons, ite_eq_right (by decide), look_front (hD' _ (by decide) (by decide)), hk]
      rfl, hcd.scalar (d := 0) (.inl rfl) hk⟩)
    (fun hk => by rw [hk]; rfl) n
  -- the multiplication
  obtain ⟨σ', e1, e2⟩ := side_call hP hH hc C env (o := true) hfr h2 n A.scratchIx io hio
    (("lhs_scalar", wd (sideScalar A.kind inst A.offset)) ::
      ("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++
      accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind)
        (b2w (true && (ptWords A.kind fun j => accWord inst (A.offset + j)).isSome))))
    (by rw [look_cons, ite_eq_right (by decide), look_cons, ite_eq_right (by decide), hout])
  refine ⟨D, σ', ?_, hD', e2 rfl⟩
  rw [accSetup_eq, toACodeL_append, List.append_assoc,
    semL_append_next _ (setup_sem C env _ σ A hl hb R), semL_append_next _ h1,
    semL_cons_next _ (by rw [ACode.sem]), semL_single, hcode, ACode.sem, AExpr.eval,
    semL_append_next _ hB, semL_single, e1, blockRes_next]
  have hv : ∀ x v : U256, vset (("lhs_scalar", x) :: ("acc_scratch",
      BitVec.ofNat 256 A.scratchPtr) :: (D ++ accV R (A.instanceCptr + 32 * A.offset)
        (ptLen A.kind) (b2w (true && (ptWords A.kind fun j =>
          accWord inst (A.offset + j)).isSome)))) "out" v =
      [("lhs_scalar", x)] ++ (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++
        accV R (A.instanceCptr + 32 * A.offset) (ptLen A.kind) v)) := by
    intro x v
    rw [← accV_out R _ _ _ v, ← vset_outer _ _ (hD' "out" (by decide) (by decide))]
    rfl
  rw [hv, restoreV_own _ _ _ (by simp [accV]), Bool.true_and]

/-! ### The right side -/

/-- The pointers of the right side: its first word, and its scalar when it has one. -/
def rhsPtrs (kind : AccKind) (b : ℕ) : Vars :=
  match kind with
  | .pointPair => [("rhs_instance_ptr", BitVec.ofNat 256 b)]
  | .pointAndScalar => [("rhs_scalar_ptr", BitVec.ofNat 256 (b + 160)),
      ("rhs_instance_ptr", BitVec.ofNat 256 b)]

/-- The pointers have no other name. -/
theorem rhsPtrs_look (kind : AccKind) (b : ℕ) (x : String) (h1 : x ≠ "rhs_instance_ptr")
    (h2 : x ≠ "rhs_scalar_ptr") : look (rhsPtrs kind b) x = none := by
  cases kind <;> simp [rhsPtrs, look, Ne.symm h1, Ne.symm h2]

/-- **The first lines of the right side** compute its pointers: the right side starts after the left
    point, or after the left point, its flag and its scalar. The rest of this part of the code is
    the load. Used by `right_sem`. -/
theorem ptrs_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (A : AccPlan)
    (h1 : look V "lhs_scalar_ptr" = some (BitVec.ofNat 256
      (A.instanceCptr + 32 * A.offset + ptLen A.kind * 32)))
    (h2 : look V "point_words" = some (BitVec.ofNat 256 (ptLen A.kind))) :
    ∃ B, toACodeL (accRhsPC A) = B ++ toACodeL (accLoadPC A "rhs" A.rhs "rhs_instance_ptr") ∧
      semL C env ω B V σ = .next (rhsPtrs A.kind
        (A.instanceCptr + 32 * (A.offset + sideLen A.kind)) ++ V) σ := by
  obtain ⟨kind, offset, limbs, limbBits, bases, scr, inv, icp, vkp, chp, thp⟩ := A
  cases kind with
  | pointPair =>
      refine ⟨[_], rfl, ?_⟩
      line [pv, h1]
      rw [show icp + 32 * offset + ptLen .pointPair * 32 = icp + 32 * (offset + sideLen .pointPair)
        by simp only [ptLen, sideLen]; omega]
      rfl
  | pointAndScalar =>
      refine ⟨[_, _], rfl, ?_⟩
      line [pv, ph, padd, h1, h2, eval_add, eval_mul]
      rw [show icp + 32 * offset + ptLen .pointAndScalar * 32 + 0x20 =
        icp + 32 * (offset + sideLen .pointAndScalar) by simp only [ptLen, sideLen]; omega]
      rfl

/-- The code of the right side's multiplication, without a tail. -/
theorem rhsMsm_code (A : AccPlan) (ht : A.tail = []) (n : ℕ) :
    ∃ io : CallIO, toACodeL (accTailsPC A) ++ toACodeL (accRhsMsmPC A n) =
        [.letE "acc_msm_len" (.op2 .sub (av "acc_pair_ptr") (av "acc_scratch")),
          .ifNZ (av "acc_msm_len") [.ifNZ (av "out") [.callFlag n "out" io]]] ∧
      io.addr = 0x0c ∧ io.inR = "inv" ∧ io.inI = A.scratchIx ∧ io.inW = 5 ∧ io.outR = "data" ∧
        io.outI = A.rhs.ix ∧ io.outW = 4 := by
  refine ⟨_, by rw [accTailsPC, ht]; rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  show 5 * (A.tail.length + 1) = 5
  rw [ht]; rfl

/-- **The rest of the validator, without a tail.**

    In words: `out` is the truth value `o` when the right side starts. The code ends normally, and
    `out` is `o` and "the right side has a value". If `o` holds and the value is `S`, `ACC_RHS_MPTR`
    holds the product and only it and the scratch changed. With `o` false the side is still decoded,
    but the call is skipped; nothing is said of the store then.

    The hypotheses `h1 … h6` are the variables that the code reads. Used by `validate_sem`. -/
theorem right_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (σ : Store) (A : AccPlan)
    (hF : ∀ f ∈ accHelpersPF (some A), C.F.lookup f.name = some (PFn.sig f).2)
    (hl : A.limbs = 7) (ht : A.tail = []) (inst : Array (Fr r)) (hcd : AccCd env A inst)
    (V : Vars) (o : Bool) (n : ℕ) (hout : look V "out" = some (b2w o))
    (h1 : look V "lhs_scalar_ptr" = some (BitVec.ofNat 256
      (A.instanceCptr + 32 * A.offset + ptLen A.kind * 32)))
    (h2 : look V "point_words" = some (BitVec.ofNat 256 (ptLen A.kind)))
    (h3 : look V "bits" = some 56) (h4 : look V "n" = some 7)
    (h5 : look V "limb_base" = some (BitVec.ofNat 256 (2 ^ 56)))
    (h6 : look V "acc_scratch" = some (BitVec.ofNat 256 A.scratchPtr)) :
    ∃ D σ', semL C env (.ordinary Pc) (toACodeL (accRhsPC A) ++
        (.letE "acc_pair_ptr" (av "acc_scratch") :: (accRhsPairPC A).toACode ::
          (toACodeL (accTailsPC A) ++ toACodeL (accRhsMsmPC A n)))) V σ =
        .next (D ++ vset V "out" (b2w (o &&
          (sideT g1 A.kind inst (A.offset + sideLen A.kind)).isSome))) σ' ∧
      (o = true → ∀ S, sideT g1 A.kind inst (A.offset + sideLen A.kind) = some S →
        SideDone g1 A.scratchIx A.rhs.ix σ σ' S) := by
  have hs := hcd.side (d := sideLen A.kind) (.inr rfl)
  obtain ⟨B, hB, hB'⟩ := ptrs_sem C env (.ordinary Pc) V σ A h1 h2
  have hE := rhsPtrs_look A.kind (A.instanceCptr + 32 * (A.offset + sideLen A.kind))
  have hE' : ∀ x, x ≠ "rhs_instance_ptr" → x ≠ "rhs_scalar_ptr" → look (rhsPtrs A.kind
      (A.instanceCptr + 32 * (A.offset + sideLen A.kind)) ++ V) x = look V x :=
    fun x a b => look_front (hE x a b)
  obtain ⟨D, σ₁, hD, hfr, e1, e2⟩ := accLoad_core C env (.ordinary Pc)
    (rhsPtrs A.kind (A.instanceCptr + 32 * (A.offset + sideLen A.kind)) ++ V) σ A hF hl "rhs"
    A.rhs "rhs_instance_ptr" (A.instanceCptr + 32 * (A.offset + sideLen A.kind)) _ (b2w o)
    (b2w_flag o) (by rw [hE' _ (by decide) (by decide), hout])
    (by cases A.kind <;> rfl)
    (hcd.fits (.inr rfl))
    (by rw [hE' _ (by decide) (by decide), h3]) (by rw [hE' _ (by decide) (by decide), h4])
    (by rw [hE' _ (by decide) (by decide), h5]) (by decide) hs
  have hD' := sideNames_of_map hD
  rw [out_if (by rw [hE' _ (by decide) (by decide), hout]),
    vset_outer _ _ (hE "out" (by decide) (by decide))] at e1
  -- the variables after the load, for a value of `out`
  obtain ⟨W, hW⟩ : ∃ W : U256 → Vars, ∀ v, W v = D ++ (rhsPtrs A.kind
      (A.instanceCptr + 32 * (A.offset + sideLen A.kind)) ++ vset V "out" v) := ⟨_, fun _ => rfl⟩
  have hWo : ∀ v, look (W v) "out" = some v := fun v => by
    rw [hW, look_front (hD' _ (by decide) (by decide)), look_front (hE _ (by decide) (by decide)),
      look_vset_same _ _ _ (mem_of_look hout)]
  have hWv : ∀ v u, vset (W v) "out" u = W u := fun v u => by
    rw [hW, hW, vset_outer _ _ (hD' _ (by decide) (by decide)),
      vset_outer _ _ (hE _ (by decide) (by decide)), vset_vset_same]
  have hWs : ∀ v, look (W v) "acc_scratch" = some (BitVec.ofNat 256 A.scratchPtr) := fun v => by
    rw [hW, look_front (hD' _ (by decide) (by decide)), look_front (hE _ (by decide) (by decide)),
      look_vset_ne _ _ _ _ (by decide), h6]
  rw [← hW] at e1
  -- the pair
  have e3 := rightPair_sem (C := C) (env := env) (ω := .ordinary Pc) (σ := σ₁) A
    (W (b2w (o && (ptWords A.kind fun j => accWord inst (A.offset + sideLen A.kind + j)).isSome)))
    (sideScalar A.kind inst (A.offset + sideLen A.kind))
    (A.instanceCptr + 32 * (A.offset + sideLen A.kind) + 160) (hcd.fits' (.inr rfl))
    (fun hk => ⟨by
      rw [hW, look_front (hD' _ (by decide) (by decide)), hk]
      rfl, hcd.scalar (.inr rfl) hk⟩)
    (fun hk => by rw [hk]; rfl) A.scratchPtr
  -- the multiplication
  obtain ⟨io, hcode, hio⟩ := rhsMsm_code A ht n
  obtain ⟨σ', e4, e5⟩ := side_call hP hH hc C env (o := o) hfr e2 n A.scratchIx io hio
    (("acc_msm_len", BitVec.ofNat 256 0xa0) ::
      ("acc_pair_ptr", BitVec.ofNat 256 (A.scratchPtr + 0xa0)) :: W (b2w (o && (ptWords A.kind
        fun j => accWord inst (A.offset + sideLen A.kind + j)).isSome)))
    (by rw [look_cons, ite_eq_right (by decide), look_cons, ite_eq_right (by decide), hWo])
  refine ⟨("acc_msm_len", BitVec.ofNat 256 0xa0) ::
    ("acc_pair_ptr", BitVec.ofNat 256 (A.scratchPtr + 0xa0)) :: (D ++ rhsPtrs A.kind
      (A.instanceCptr + 32 * (A.offset + sideLen A.kind))), σ', ?_, e5⟩
  have hp : ∀ v τ, (ACode.letE "acc_pair_ptr" (av "acc_scratch")).sem C env (.ordinary Pc) (W v) τ =
      .next (("acc_pair_ptr", BitVec.ofNat 256 A.scratchPtr) :: W v) τ := fun v τ => by
    rw [ACode.sem, AExpr.eval, hWs]; rfl
  have hm : ∀ v τ, (ACode.letE "acc_msm_len" (.op2 .sub (av "acc_pair_ptr")
      (av "acc_scratch"))).sem C env (.ordinary Pc)
      (("acc_pair_ptr", BitVec.ofNat 256 (A.scratchPtr + 0xa0)) :: W v) τ =
      .next (("acc_msm_len", BitVec.ofNat 256 0xa0) ::
        ("acc_pair_ptr", BitVec.ofNat 256 (A.scratchPtr + 0xa0)) :: W v) τ := fun v τ => by
    rw [ACode.sem, AExpr.eval, AExpr.eval, AExpr.eval, look_cons, ite_eq_left rfl, look_cons,
      ite_eq_right (by decide), hWs, Option.getD_some, Option.getD_some,
      eval_sub (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [hB, hcode, List.append_assoc, semL_append_next _ hB', semL_append_next _ e1,
    semL_cons_next _ (hp _ _), semL_cons_next _ e3, semL_cons_next _ (hm _ _), semL_single,
    ACode.sem, ite_eq_left (by rw [AExpr.eval, look_cons, ite_eq_left rfl]; decide), semL_single,
    e4, blockRes_next, restoreV_same _ _ (vset_length _ _ _)]
  refine congrArg (fun U => Res.next U σ') ?_
  show _ :: _ :: vset (W _) "out" _ = _
  rw [hWv, hW, List.cons_append, List.cons_append, List.append_assoc]

end Sides

end Midfall.Proofs.Algebra.Stages
