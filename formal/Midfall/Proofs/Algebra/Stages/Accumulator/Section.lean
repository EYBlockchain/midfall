import Midfall.Proofs.Algebra.Stages.Accumulator.Validate
import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.Scope

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Section: the section of the accumulator

## Purpose
For a key that the planner accepts, with an accumulator and no scalar after it, the section
computes `accT`. Layer: algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `validate_sem`: the whole validator, on the two sides.
* `acc_plan`: what the planner checked of the accumulator.
* `acc_sem`: **the section computes `accT`**, for a key with an accumulator and no tail.

## Proof strategy
`validate_sem` puts `left_sem` and `right_sem` (`Validate.lean`) in a row. The section is the call
of the validator, which puts `out` in `success`, and the test that rejects when it is 0
(`require_sem`). `accT_eq` says that `accT` has a value exactly when both sides have one. The two
products are in different slots (`acc_slots`), and the scratch is another region, so the right side
keeps the left one's result.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws`, as hypotheses.

## Not covered
A key with an accumulator and a tail: `ht` excludes it. `Plan.build` refuses it
(`Generated.tail`).

## References
`Midfall/Ir/Blocks/VkLoad.lean` (`accPrecheckPC`), `Midfall/Spec/Supported.lean`
(`AccSupported`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan QuotientSizes ThetaSlot)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc

section Sides
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- The code of the validator is the left side and the right side. -/
theorem validate_code (A : AccPlan) (n : ℕ) : accValidateI A n =
    (toACodeL (accSetupPC A) ++ [.letE "acc_scratch" (al A.scratchPtr), (accLhsMsmPC A n).toACode])
      ++ (toACodeL (accRhsPC A) ++ (.letE "acc_pair_ptr" (av "acc_scratch") ::
        (accRhsPairPC A).toACode ::
          (toACodeL (accTailsPC A) ++ toACodeL (accRhsMsmPC A (n + 1))))) := by
  rw [accValidateI, accValidatePF]
  simp only [toACodeL_append, List.append_assoc]
  rfl

/-- **The validator on its two sides.**

    In words: on a calldata with the accumulator's words, with `success = 1`, the body of
    `validate_public_accumulator` ends normally. `out` is 1 exactly when both sides have a value.
    The store goes from `σ` over `σ₁` to `σ'`: if the left side has a value, its product was written
    on the way to `σ₁`; if the right one has a value too, its product was written after it.

    Used by `acc_sem`. -/
theorem validate_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (σ : Store) (A : AccPlan)
    (hF : ∀ f ∈ accHelpersPF (some A), C.F.lookup f.name = some (PFn.sig f).2)
    (hl : A.limbs = 7) (hb : A.limbBits = 56) (ht : A.tail = []) (inst : Array (Fr r))
    (hcd : AccCd env A inst) (R : U256) (n : ℕ) :
    ∃ D σ₁ σ', semL C env (.ordinary Pc) (accValidateI A n) (accV0 R) σ =
        .next (D ++ [("success", 1), ("r", R), ("out",
          b2w ((sideT g1 A.kind inst A.offset).isSome &&
            (sideT g1 A.kind inst (A.offset + sideLen A.kind)).isSome))]) σ' ∧
      ∀ L, sideT g1 A.kind inst A.offset = some L →
        SideDone g1 A.scratchIx A.lhs.ix σ σ₁ L ∧
        ∀ S, sideT g1 A.kind inst (A.offset + sideLen A.kind) = some S →
          SideDone g1 A.scratchIx A.rhs.ix σ₁ σ' S := by
  obtain ⟨D, σ₁, h1, hD, h2⟩ := left_sem hP hH hc C env σ A hF hl hb inst hcd R n
  have hk : ∀ x, x ≠ "acc_scratch" → x ≠ "lhs_ok" → x ≠ "lhs_is_id" → ∀ W,
      look (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++ W)) x = look W x := by
    intro x a b c W
    rw [look_cons, ite_eq_right (Ne.symm a), look_front (hD x b c)]
  obtain ⟨D', σ', h3, h4⟩ := right_sem (g1 := g1) hP hH hc C env σ₁ A hF hl ht inst hcd
    (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++ accV R (A.instanceCptr + 32 * A.offset)
      (ptLen A.kind) (b2w (sideT g1 A.kind inst A.offset).isSome)))
    (sideT g1 A.kind inst A.offset).isSome (n + 1)
    (hk "out" (by decide) (by decide) (by decide) _)
    (hk "lhs_scalar_ptr" (by decide) (by decide) (by decide) _)
    (hk "point_words" (by decide) (by decide) (by decide) _)
    (hk "bits" (by decide) (by decide) (by decide) _)
    (hk "n" (by decide) (by decide) (by decide) _)
    (hk "limb_base" (by decide) (by decide) (by decide) _) (by rw [look_cons, ite_eq_left rfl])
  have hv : ∀ v, vset (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++ accV R
      (A.instanceCptr + 32 * A.offset) (ptLen A.kind)
        (b2w (sideT g1 A.kind inst A.offset).isSome))) "out" v =
      (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++ (accV R
        (A.instanceCptr + 32 * A.offset) (ptLen A.kind) v).take 8)) ++
        [("success", 1), ("r", R), ("out", v)] := by
    intro v
    rw [List.cons_append, List.append_assoc]
    show _ :: vset (D ++ _) "out" v = _
    rw [vset_outer _ _ (hD "out" (by decide) (by decide)), accV_out]
    rfl
  refine ⟨D' ++ (("acc_scratch", BitVec.ofNat 256 A.scratchPtr) :: (D ++ (accV R
    (A.instanceCptr + 32 * A.offset) (ptLen A.kind) (b2w ((sideT g1 A.kind inst A.offset).isSome &&
      (sideT g1 A.kind inst (A.offset + sideLen A.kind)).isSome))).take 8)), σ₁, σ', ?_,
    fun L hL => ⟨h2 L hL, h4 (by rw [hL]; rfl)⟩⟩
  rw [validate_code, semL_append_next _ h1, h3, hv, List.append_assoc]

/-! ### The section -/

/-- **The test `if iszero(success) { revert(0, 0) }`**: nothing happens when `success` is 1, and the
    run is rejected when it is 0. -/
theorem require_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (o : Bool)
    (hs : look V "success" = some (b2w o)) :
    semL C env ω [requireSuccessP] V σ = if o then .next V σ else .reject := by
  cases o <;>
    simp [requireSuccessP, semL, ACode.sem, AExpr.eval, av, hs, Op1.eval, blockRes, b2w]

/-- The slots of the two points are the plan's, and they are different. -/
theorem acc_slots {p : Plan} {A : AccPlan} (hA : p.acc = some A) :
    A.lhs.ix = slotIx p .accLhs ∧ A.rhs.ix = slotIx p .accRhs ∧
      slotIx p .accRhs = slotIx p .accLhs + 4 := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine ⟨rfl, rfl, ?_⟩
  show (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 22 -
      p.layout.challengeMptr) / 32 =
    (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 18 -
      p.layout.challengeMptr) / 32 + 4
  omega

/-- **What the planner checked of the accumulator, without a tail**: 7 limbs of 56 bits, and the
    public inputs end with the accumulator (`AccSupported`, `PlanError.accumulator`). The pointers
    of the plan are those of the memory layout. Used by `acc_sem`. -/
theorem acc_plan {I : GenInput} {z : QuotientSizes} {p : Plan} (hp : Plan.of I z = .ok p)
    {A : AccPlan} (hA : p.acc = some A) (ht : p.accTail = 0) :
    A.limbs = 7 ∧ A.limbBits = 56 ∧ A.tail = [] ∧ A.instanceCptr = p.layout.instanceCptr ∧
      A.offset + 2 * sideLen A.kind = p.ni := by
  have h := checked_of_plan hp
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  have hs := h.accumulator e (by rw [← h.input]; exact he)
  have htail : p.accTail = p.ni - (e.offset + accPayloadWords e.kind) := by
    unfold Midfall.Gen.Plan.accTail; rw [he]
  have hni : I.ni = p.ni := by rw [← h.input]; rfl
  rw [hni] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hb : p.accBases = [] := by rw [Midfall.Gen.Plan.accBases, ite_eq_left ht]
  obtain ⟨o, nl, nb, kind⟩ := e
  cases kind with
  | pointPair =>
      refine ⟨h1, h2, rfl, rfl, ?_⟩
      show o + 8 = p.ni
      exact h4
  | pointAndScalar =>
      refine ⟨h1, h2, hb, rfl, ?_⟩
      show o + 12 = p.ni
      simp only [accPayloadWords] at h3 htail
      omega

/-- **The accumulator's section, when there is one and it has no tail.**

    In words: let the planner accept the key, with an accumulator and no scalar after it. On a
    calldata with the public inputs `inst`, the section computes `accT`. If the words decode to two
    points of the group (with their scalars), it ends normally, `ACC_LHS_MPTR` and `ACC_RHS_MPTR`
    hold the two products, and only the slots `accW` changed. If they do not, it is rejected.

    `ht`: **the tail must be empty.** `Plan.of` accepts a tail
    (`ni = offset + 12 + (1 + fixed + permutation columns)`, which `AccSupported` allows);
    `Plan.build` refuses it (`Generated.tail`). With a tail a scalar 0 is skipped, so the code
    sends a shorter input than the annotation says, and the meaning's call fails: `accT` has a value
    and the meaning rejects.

    Honest precompiles used: `0x0c` with one pair (`Eip2537.Holds.g1Msm1`, `.g1Decodes`), twice.
    From the codec: `eipRoundtrip`, `ofEip_toEip`, `toEip_one` (flag 1), `eipShape`, `eipWidth`.

    `hcd` is `calldata_bound`. Used by `acc_refines`. -/
theorem acc_sem {I : GenInput} {z : QuotientSizes} {p : Plan} (hp : Plan.of I z = .ok p)
    {A : AccPlan} (hA : p.acc = some A) (ht : p.accTail = 0) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv)
    (hcd : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256) (hF : AccHelpers C p)
    (vk : VerifyingKey (Fr r) G₁) :
    RefinesIn (accW p) (fun inst _ => InstCd env p inst) (RepAcc g1 p) (accT g1 P.g₁ p vk)
      (semL C env (.ordinary Pc) (accC p)) := by
  intro inst V σ hV hi
  obtain ⟨hl, hb, htl, hip, hoff⟩ := acc_plan hp hA ht
  obtain ⟨hL, hR, hne⟩ := acc_slots hA
  have hF' : ∀ f ∈ accHelpersPF (some A), C.F.lookup f.name = some (PFn.sig f).2 := by
    rw [← hA]; exact hF
  have hcd' : AccCd env A inst := ⟨by rw [hoff, hip]; exact hcd, fun j hj => by
    rw [hip]; exact hi.2 _ (by omega)⟩
  obtain ⟨hs, hr⟩ := hV
  generalize rW = R at hr
  obtain ⟨D, σ₁, σ', h1, h2⟩ := validate_sem (g1 := g1) hP hH hc C env σ A hF' hl hb htl inst hcd'
    R 0
  have ha : [av "success", av "r"].map (AExpr.eval env V σ) = [1, R] := by
    simp [AExpr.eval, hs, hr]
  have hcall := call_next (d := false) (xs := ["success"]) (V := V)
    (args := [av "success", av "r"])
    (hF' (accValidatePF A 0) (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    ((congrArg (fun vs => semL C env _ _ (fnEnv _ vs) σ) ha).trans h1) rfl
  -- the caller: `success := …`, then the test
  have hm : semL C env (.ordinary Pc) (accC p) V σ =
      if (sideT g1 A.kind inst A.offset).isSome &&
        (sideT g1 A.kind inst (A.offset + sideLen A.kind)).isSome then
          .next (vset V "success" 1) σ' else .reject := by
    unfold accC
    rw [hA]
    dsimp only
    rw [accPrecheckPC_toACode]
    refine (semL_cons_next _ hcall).trans ?_
    refine (require_sem C env _ _ σ' ((sideT g1 A.kind inst A.offset).isSome &&
        (sideT g1 A.kind inst (A.offset + sideLen A.kind)).isSome)
      (look_vset_same _ _ _ (mem_of_look hs))).trans ?_
    split
    · rename_i h; rw [h]; rfl
    · rfl
  unfold RunsTo
  rw [hm, accT_eq hA ht, bothT]
  cases hT : sideT g1 A.kind inst A.offset with
  | none => rfl
  | some L =>
      cases hT' : sideT g1 A.kind inst (A.offset + sideLen A.kind) with
      | none => rfl
      | some S =>
          obtain ⟨⟨a1, a2⟩, h3⟩ := h2 L hT
          obtain ⟨b1, b2⟩ := h3 S hT'
          rw [hL] at a1 a2
          rw [hR] at b1 b2
          refine ⟨_, σ', by rw [vset_self _ _ _ hs]; rfl, ⟨rfl, fun j hj => ?_, b1⟩, fun k hk => ?_⟩
          · refine (b2 _ (fun j' hj' h => ?_) fun j' _ h => ?_).trans (a1 j hj)
            · have := (Slot.mem.inj h).2
              omega
            · exact absurd (Slot.mem.inj h).1 (by decide)
          · have n1 : ∀ j < 4, k ≠ .mem .data (slotIx p .accLhs + j) := fun j hj h =>
              hk ⟨A, hA, .inl ⟨j, hj, h⟩⟩
            have n2 : ∀ j < 4, k ≠ .mem .data (slotIx p .accRhs + j) := fun j hj h =>
              hk ⟨A, hA, .inr (.inl ⟨j, hj, h⟩)⟩
            have n3 : ∀ j < 5, k ≠ .mem .inv (A.scratchIx + j) := fun j hj h =>
              hk ⟨A, hA, .inr (.inr ⟨j, by omega, h⟩)⟩
            exact (b2 k n2 n3).trans (a2 k n1 n3)

end Sides

end Midfall.Proofs.Algebra.Stages
