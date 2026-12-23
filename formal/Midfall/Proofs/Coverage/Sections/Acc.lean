import Midfall.Gen.Main
import Midfall.Proofs.Coverage.Sections.Acc.Validate

/-!
# Midfall.Proofs.Coverage.Sections.Acc: the accumulator's early check is accepted

## Purpose
Task S4 of `docs/COVERAGE.md`. After the key section the main block validates the public
accumulator, if there is one: `success := validate_public_accumulator(success, r)`, then a test of
`success`. The check accepts this and ends with the cut it started from. Layer: coverage (SPEC §3,
§11).

## Main definitions
* `AccFacts m A`: **what the section needs of the plan's accumulator record `A`**, on the memory map
  `m`. Its proof from the plan is `AccFacts.of_plan` (`Sections/Acc/OfPlan.lean`).

## Main statements
* `acc_ok`: **the section is accepted**: without an accumulator, for a point pair, and for a point
  and scalar without scalars for fixed bases.

## Proof strategy
1. `AccFacts.at`: the plan's addresses are words of the layout (`AccAt`), by arithmetic.
2. `decTab_of`: the decoders are in the table, because `accHelpersPF` lists them. The table has one
   entry of `load_acc_point`, annotated for the left slot; the right call is annotated for another
   slot, and both print the same function.
3. `validate_ok` gives the validator's body, `Acc1.call` its call. The helper returns a flag, so
   `success` is a flag after the call, and its test makes the state clean (`Acc1.guardS`).

## Assumptions
None (kernel axioms only).

## Not covered
An accumulator with scalars for fixed bases (`AccFacts.noTail`; PLAN §3, decision 81).

## References
SPEC §11; `docs/COVERAGE.md` §3; the builder `Midfall/Ir/Blocks/Accumulator.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Proofs.Yul Midfall.Proofs.Lowering
open AccCheck

/-- **What the accumulator's check needs of the plan's record `A`**, on the memory map `m`. -/
structure AccFacts (m : MainMap) (A : AccPlan) : Prop where
  /-- No scalar for a fixed base follows the accumulator (PLAN §3, decision 81). -/
  noTail : A.fixedBases = []
  /-- `VK_MPTR` is the payload's region. Used only with a tail, kept for that case. -/
  vk : A.vkMptr = m.vk
  /-- `CHALLENGE_MPTR` is where `data` starts. -/
  ch : A.challengeMptr = m.dataBase
  /-- The scratch's words are counted from the end of `data`. -/
  inv : A.invMptr = m.sel
  /-- The scratch is a word above `data`, and one pair (five words) ends before the end of generated
      memory. It may overlap the selector sums, which are not in use yet. -/
  scratch : m.sel ≤ A.scratchPtr ∧ (A.scratchPtr - m.sel) % 32 = 0 ∧ A.scratchPtr + 0xa0 ≤ m.top
  /-- The 26 words from `THETA_MPTR` on are words of `data`; the two points are the words 18 to
      25. -/
  theta : m.dataBase ≤ A.thetaMptr ∧ (A.thetaMptr - m.dataBase) % 32 = 0 ∧
    A.thetaMptr + 32 * 26 ≤ m.sel
  /-- The number of limbs of a coordinate does not wrap when the code adds 3 to it. -/
  limbs : A.limbs + 3 < 2 ^ 256

/-- **The plan's addresses are words of the layout.** The scratch is word `scratchIx` of `inv`, and
    the two points are inside `data`. -/
theorem AccFacts.at {L : Layout} {m : MainMap} {A : AccPlan} (h : IsMain L m)
    (hA : AccFacts m A) : AccAt L A := by
  obtain ⟨s1, s2, s3⟩ := hA.scratch
  obtain ⟨t1, t2, t3⟩ := hA.theta
  constructor <;>
    simp only [Layout.addr, AccPlan.scratchIx, AccPlan.lhs, AccPlan.rhs, accLhsSlot, accRhsSlot,
      thetaG1, dataIx, h.inv, h.dat, hA.inv, hA.ch] <;> omega

/-- **The decoders are in the table**, if the table has every helper the contract prints for the
    accumulator `A`; the point's decoder with any annotation `i`. -/
theorem decTab_of {C : Ctx} {A : AccPlan}
    (hF : ∀ f ∈ accHelpersPF (some A), C.F.lookup f.sig.1 = some f.sig.2) :
    DecTab C A.kind A.limbs ∧
      ∀ i, C.F.lookup "load_acc_point" = some (accPointPF A.kind A.limbs i).sig.2 := by
  simp only [accHelpersPF, accDecodersPF, List.cons_append, List.nil_append, List.forall_mem_cons]
    at hF
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hF
  refine ⟨⟨h1, h2, h3, h4⟩, fun i => ?_⟩
  revert h5
  cases A.kind <;> exact id

/-- **S4: the accumulator's early check is accepted**, and keeps the cut: `r` is known, the payload
    and `data` are meaningful, no failure is untested.

    * `hA`: if there is an accumulator, its record has the facts `AccFacts`.
    * `hF`: the helpers printed for the accumulator are in the table.

    Without an accumulator there is no code. It says nothing on what the check computes. -/
theorem acc_ok {C : Ctx} {m : MainMap} (h : IsMain C.L m) (hm : m.ok = true) (M : MainPlan)
    (hA : ∀ A, M.acc = some A → AccFacts m A)
    (hF : ∀ f ∈ accHelpersPF M.acc, C.F.lookup f.sig.1 = some f.sig.2) :
    Acc C none (cutS C.L baseNames false true) (toACodeL M.accPart)
      (cutS C.L baseNames false true) := by
  -- Strategy: no accumulator, no code. Otherwise the call by `Acc1.call`, from a bound that
  -- forgets the arguments, and then the test of `success`.
  cases hM : M.acc with
  | none =>
      simp only [MainPlan.accPart, hM]
      exact Acc.nil (SLe.refl _ _)
  | some A =>
      have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
      have hf := hA A hM
      rw [hM] at hF
      obtain ⟨hD, hP⟩ := decTab_of hF
      have hl : C.F.lookup "validate_public_accumulator" = some (accValidatePF A 0).sig.2 :=
        hF (accValidatePF A 0) (by simp [accHelpersPF])
      have ht : A.tail = [] := by
        unfold AccPlan.tail
        split
        · rfl
        · exact hf.noTail
      have hb := validate_ok (fs := some ["success", "r", "out"]) h hm (hf.at h) ht hf.limbs hD hP 0
      rw [vcN_eq] at hb
      simp only [MainPlan.accPart, hM, accPrecheckPC_toACode, requireSuccessP]
      have hsig : (accValidatePF A 0).sig.2 =
        ⟨["success", "r"], ["out"], emitL (accValidateI A 0)⟩ := rfl
      rw [hsig] at hl
      generalize accValidateI A 0 = inst at hl hb ⊢
      refine Acc.cons
        (T1 :=
          { ns := baseNames, K := [("r", BitVec.ofNat 256 frMod)], D := persD C.L false,
            clean := false, flags := ["success"] })
        ((Acc1.call (S := cutS C.L baseNames false true) (decl := false)
          (rets := ["success"])
          (S0 :=
              { ns := ["success", "r", "out"], K := [], D := persD C.L false, clean := true,
                flags := [] })
          (V :=
              { ns := ["success", "r", "out"], K := [], D := persD C.L false, clean := false,
                flags := ["out"] }) hl ?_ rfl (by simp)
          ?_ (stmtsBeq_refl _) rfl (by simp) (by simp [baseNames, cutS]) ?_ (hb.toV _)
          (exitTo_cons rfl) ?_).weaken ?_)
        (Acc.cons (Acc1.guardS (by simp [baseNames]) (Or.inr (by simp)) rfl) (Acc.nil ?_))
      · simp [AExpr.ok, cutS, baseNames]
      · exact List.all_eq_true.mpr fun y hy => hv y fun e => by subst e; simp at hy
      · exact ⟨rfl, fun _ _ hh => (by cases hh), DLe.refl _ _, Or.inl rfl⟩
      · exact ⟨rfl, fun _ _ hh => (by cases hh), DLe.refl _ _,
          Or.inr ⟨rfl, show ∀ y ∈ ["out"], y ∈ scopeF ["success", "r", "out"] ["out"] by decide⟩⟩
      · refine ⟨rfl, KLe.kset_fresh none rfl, DLe.refl _ _, ?_⟩
        cases hnf : noFlagL inst
        · exact Or.inr ⟨rfl, by simp [callPost, callFlags, retFlags, hnf]⟩
        · exact Or.inl (by simp [callPost, callClean, hnf, cutS])
      · exact SLe.refl _ _

end Midfall.Proofs.Coverage
