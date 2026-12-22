import Midfall.Proofs.Algebra.Stages.Opening.CallsOne
import Midfall.Proofs.Algebra.Stages.Opening.PairAlpha
import Midfall.Proofs.Algebra.Stages.Opening.PairStore
import Midfall.Proofs.Algebra.Stages.Scope

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairBatch: the batching with the accumulator (W7)

## Purpose
With a public accumulator, the contract adds to each point of the pairing `α` times the
accumulator's point of the same side, `α` hashed from the four points. This file proves that the
block computes the typed `batchT`. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `RepBatchIn`: what the batching reads.

## Main statements
* `foldAcc_sem`: one side of the batching, `P := P + α · P'`.
* `batchHash_sem`: the first half of the block: the frame, the hash, and `α` in its variable.
* `batch_refines`: **the block computes `batchT`.**
* `batch_stable_vk`: the block writes no word of the key.

## Proof strategy
The first half fills 17 words of the scratch region `bat` and only reads `data`; `batchAlpha_word`
gives the value of `α`. Each side is then a copy, a multiplication, a copy and an addition
(`mulCall_sem`, `addCall_sem`). The right side is written first: its slot is neither an
accumulator's slot nor the left slot, by arithmetic on the indices (`openIx_word`). The code adds in
the other order than `batchT`; the group is commutative.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws` and `KeccakIs`, as hypotheses.

## Not covered
That the accumulator's points are group elements: it is part of `RepAcc`, which the accumulator's
check gives.

## References
`Midfall/Ir/Blocks/Pairing.lean` (`accBatchPC`);
`templates/partials/verifier/FinalPairing.yul:15-58`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars semL look toACodeL PCode lowIx G1Slot
  RegionName pv ph pn pd padd)
open Midfall.Gen (Plan)

/-- A copy of a named point to a frame, as a statement: four words of `data` are copied. The extra
    spaces of the printed form (`k`, `f`) do not matter. -/
theorem copyTo_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (s : G1Slot)
    (dst : Midfall.Ir.PExpr) (reg : RegionName) (i k f : ℕ) :
    (s.copyTo dst reg i k f).toACode.sem C env ω V σ =
      .next V (σ.setM reg i "data" s.ix 4) := by
  simp only [G1Slot.copyTo, PCode.toACode, Midfall.Ir.ACode.sem]

/-- Leaving a scope that bound two variables drops the two. -/
theorem restoreV_two (V : Vars) (a b : String × U256) :
    Midfall.Ir.restoreV V (a :: b :: V) = V := by
  have h : (a :: b :: V).length - V.length = 2 := by simp only [List.length_cons]; omega
  rw [Midfall.Ir.restoreV, h]
  rfl

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **What the batching reads**: the accumulator's two points, if the configuration has one, and
    the two points of the proof. The first part says that the typed value and the plan agree on
    whether there is an accumulator. -/
def RepBatchIn (g1 : G1Codec G₁) (p : Plan) (a : Option (G₁ × G₁) × PairIn G₁) (σ : Store) : Prop :=
  a.1.isSome = p.acc.isSome ∧ RepAcc g1 p a.1 σ ∧ RepPair g1 p a.2 σ

/-- **One side of the batching**: the point `K` at the slot `kzg` becomes `K + α · A`, with `A` at
    the slot `acc` and `α` in its variable. The variables do not change, and only eight words of the
    frame and the slot `kzg` do.

    No hypothesis on the two slots: both are read before `kzg` is written. -/
theorem foldAcc_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (b : ℕ)
    (kzg acc : G1Slot) (t : List Midfall.Ir.Trivia) (site : ℕ) (K A : G₁) (α : Fr r)
    (hV : look V "success" = some 1) (hα : look V "acc_pair_alpha" = some (wd α))
    (hK : RepPt g1 "data" kzg.ix K σ) (hA : RepPt g1 "data" acc.ix A σ) :
    ∃ σ', semL C env (Oracle.ordinary Pc) (toACodeL (Midfall.Ir.foldAccPC b kzg acc t site)) V σ =
        .next V σ' ∧ RepPt g1 "data" kzg.ix (K * gsmul α A) σ' ∧
      ∀ k, ¬ (regionW "bat" b 8 k ∨ regionW "data" kzg.ix 4 k) → σ' k = σ k := by
  -- 1. the accumulator's point, 2. the scalar after it
  set σ₁ := σ.setM "bat" b "data" acc.ix 4 with h₁
  have f₁ : ∀ k, ¬ regionW "bat" b 4 k → σ₁ k = σ k := setM_frame _ _ _ _ _ _
  set σ₂ := σ₁.set (.mem "bat" (b + 4)) (wd α) with h₂
  have f₂ : ∀ k, ¬ regionW "bat" (b + 4) 1 k → σ₂ k = σ₁ k := set_frame _ _ _ _
  have e₂ : (PCode.store (padd (pv "batch_ptr") (ph 0x80)) "bat" (b + 4)
      (pv "acc_pair_alpha")).toACode.sem C env (Oracle.ordinary Pc) V σ₁ = .next V σ₂ := by
    simp only [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
      Midfall.Ir.AExpr.eval, hα, Option.getD_some, h₂]
  -- 3. their product
  obtain ⟨σ₃, e₃, r₃, f₃⟩ := mulCall_sem hP hH hc C env V σ₂ site
    { addr := 0x0c, inE := pv "batch_ptr", inR := "bat", inI := b, inW := 5,
      outE := pv "batch_ptr", outR := "bat", outI := b, outW := 4 }
    rfl rfl rfl A α hV
    ((RepPt.copy hA).frame f₂ fun j hj => by simp only [regionW_mem]; omega)
    (by simp [h₂, Store.set])
  dsimp only at r₃ f₃
  -- 4. the proof's point after it, and 5. the sum, to the proof's slot
  set σ₄ := σ₃.setM "bat" (b + 4) "data" kzg.ix 4 with h₄
  have f₄ : ∀ k, ¬ regionW "bat" (b + 4) 4 k → σ₄ k = σ₃ k := setM_frame _ _ _ _ _ _
  have hK₃ : RepPt g1 "data" kzg.ix K σ₃ :=
    ((hK.frame f₁ fun j hj => by simp [regionW_mem]).frame f₂
      fun j hj => by simp [regionW_mem]).frame f₃ fun j hj => by simp [regionW_mem]
  obtain ⟨σ₅, e₅, r₅, f₅⟩ := addCall_sem hP hH hc C env V σ₄ (site + 1)
    { addr := 0x0b, inE := pv "batch_ptr", inR := "bat", inI := b, inW := 8,
      outE := kzg.e, outR := "data", outI := kzg.ix, outW := 4 }
    rfl rfl rfl (gsmul α A) K hV
    (r₃.frame f₄ fun j hj => by simp only [regionW_mem]; omega) (RepPt.copy hK₃)
  dsimp only at r₅ f₅
  refine ⟨σ₅, ?_, by rw [mul_comm]; exact r₅, fun k hk => ?_⟩
  · unfold Midfall.Ir.foldAccPC
    simp only [toACodeL]
    refine (semL_cons_next _ (copyTo_sem C env _ V σ acc _ _ _ 0 0)).trans ?_
    refine (semL_cons_next _ e₂).trans ((semL_cons_next _ e₃).trans ?_)
    refine (semL_cons_next _ (copyTo_sem C env _ V σ₃ kzg _ _ _ 0 0)).trans ?_
    refine (semL_cons_next _ e₅).trans ?_
    rfl
  · have hb : ∀ {i n}, b ≤ i → i + n ≤ b + 8 → ¬ regionW "bat" i n k :=
      fun h1 h2 h => hk (.inl (regionW_sub h h1 h2))
    rw [f₅ k fun h => hk (.inr h), f₄ k (hb (by omega) (by omega)),
      f₃ k (hb (by omega) (by omega)), f₂ k (hb (by omega) (by omega)),
      f₁ k (hb (by omega) (by omega))]

/-- **The first half of the batching**, decorations dropped: the frame, the hash, and `α` in its
    variable. The statements of `accBatchPC` before the two sides. -/
def batchHashC (P : Midfall.Ir.PairingPlan) : List Midfall.Ir.ACode :=
  let b := lowIx P.lowMptr P.batchPtr
  let at' (k : ℕ) : Midfall.Ir.PExpr := padd (pv "batch_ptr") (ph k)
  toACodeL
    [.letE "batch_ptr" (ph P.batchPtr),
     .store (pv "batch_ptr") "bat" b (ph Midfall.Ir.pairingBatchTag),
     (Midfall.Ir.pairingRhsSlot P.challengeMptr P.thetaMptr).copyTo (at' 0x20) "bat" (b + 1) 1,
     (Midfall.Ir.pairingLhsSlot P.challengeMptr P.thetaMptr).copyTo (at' 0xa0) "bat" (b + 5) 1,
     (Midfall.Ir.accRhsSlot P.challengeMptr P.thetaMptr).copyTo (at' 0x120) "bat" (b + 9) 0 4,
     (Midfall.Ir.accLhsSlot P.challengeMptr P.thetaMptr).copyTo (at' 0x1a0) "bat" (b + 13) 0 4,
     .letE "acc_pair_alpha"
       (.op2 .mod (.keccak (pv "batch_ptr") (ph 0x220) "bat" b 17) (pv "r")),
     .ifNZ (.op1 .iszero (pv "acc_pair_alpha")) [.assign "acc_pair_alpha" (pd 1)] true]

/-- **The block is the first half, then the right side, then the left side.** The comments of the
    two sides are dropped with the other decorations. -/
theorem accBatchPC_split (P : Midfall.Ir.PairingPlan) (s : ℕ) :
    (Midfall.Ir.accBatchPC P s).toACode = .block (batchHashC P ++
      (toACodeL (Midfall.Ir.foldAccPC (lowIx P.lowMptr P.batchPtr)
        (Midfall.Ir.pairingRhsSlot P.challengeMptr P.thetaMptr)
        (Midfall.Ir.accRhsSlot P.challengeMptr P.thetaMptr) [] s) ++
      toACodeL (Midfall.Ir.foldAccPC (lowIx P.lowMptr P.batchPtr)
        (Midfall.Ir.pairingLhsSlot P.challengeMptr P.thetaMptr)
        (Midfall.Ir.accLhsSlot P.challengeMptr P.thetaMptr) [] (s + 2)))) := by
  unfold Midfall.Ir.accBatchPC
  simp only [PCode.toACode, Midfall.Ir.toACodeL_append, List.append_assoc]
  rfl

/-- **The test for a zero scalar**: `if iszero(alpha) { alpha := 1 }`, on a variable just bound. -/
theorem fixAlpha_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (W : Vars) (σ : Store) (w : U256) :
    (PCode.ifNZ (.op1 .iszero (pv "acc_pair_alpha")) [.assign "acc_pair_alpha" (pd 1)]
      true).toACode.sem C env ω (("acc_pair_alpha", w) :: W) σ =
      .next (("acc_pair_alpha", if w = 0 then 1 else w) :: W) σ := by
  by_cases h0 : w = 0
  · subst h0
    simp [PCode.toACode, Midfall.Ir.PExpr.toAExpr, semL, Midfall.Ir.ACode.sem, toACodeL,
      Midfall.Ir.AExpr.eval, Midfall.Ir.look_cons, Midfall.Ir.Op1.eval, Midfall.Ir.vset,
      YulSemantics.EVM.b2w, Midfall.Ir.restoreV]
  · have h0' : ¬ w = 0#256 := h0
    simp [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
      Midfall.Ir.AExpr.eval, Midfall.Ir.look_cons, Midfall.Ir.Op1.eval, h0',
      YulSemantics.EVM.b2w]

omit [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
/-- **The first half of the batching.**

    In words: from the four points in `data`, the statements leave `α` in the variable
    `acc_pair_alpha`, in front of the frame's address, and change only the 17 words of the frame.
    A hash that is 0 modulo `r` gives 1. -/
theorem batchHash_sem (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (ω : Oracle)
    (H : Halo2.Hash) (hk : KeccakIs env H) (p : Plan) (V : Vars) (σ : Store) (AL AR : G₁)
    (k : PairIn G₁) (hr : look V "r" = some rW)
    (hA : RepAcc g1 p (some (AL, AR)) σ) (hK : RepPair g1 p k σ) :
    ∃ σ', semL C env ω (batchHashC p.pairing) V σ =
        .next (("acc_pair_alpha", wd (batchAlpha (p := r) H g1 k.lhs k.rhs AL AR)) ::
          ("batch_ptr", BitVec.ofNat 256 p.pairing.batchPtr) :: V) σ' ∧
      ∀ q, ¬ regionW "bat" (lowIx p.layout.low p.layout.pairingBatchStart) 17 q → σ' q = σ q := by
  set b := lowIx p.layout.low p.layout.pairingBatchStart with hb
  set W : Vars := ("batch_ptr", BitVec.ofNat 256 p.pairing.batchPtr) :: V with hW
  obtain ⟨hAL, hAR⟩ := hA
  obtain ⟨hKL, hKR⟩ := hK
  -- the frame, word group by word group
  set σ₁ := σ.set (.mem "bat" b) (BitVec.ofNat 256 Midfall.Ir.pairingBatchTag) with h₁
  have f₁ : ∀ q, ¬ regionW "bat" b 1 q → σ₁ q = σ q := set_frame _ _ _ _
  set σ₂ := σ₁.setM "bat" (b + 1) "data" (p.opening.ix .pairingRhs) 4 with h₂
  have f₂ : ∀ q, ¬ regionW "bat" (b + 1) 4 q → σ₂ q = σ₁ q := setM_frame _ _ _ _ _ _
  set σ₃ := σ₂.setM "bat" (b + 5) "data" (p.opening.ix .pairingLhs) 4 with h₃
  have f₃ : ∀ q, ¬ regionW "bat" (b + 5) 4 q → σ₃ q = σ₂ q := setM_frame _ _ _ _ _ _
  set σ₄ := σ₃.setM "bat" (b + 9) "data" (slotIx p .accRhs) 4 with h₄
  have f₄ : ∀ q, ¬ regionW "bat" (b + 9) 4 q → σ₄ q = σ₃ q := setM_frame _ _ _ _ _ _
  set σ₅ := σ₄.setM "bat" (b + 13) "data" (slotIx p .accLhs) 4 with h₅
  have f₅ : ∀ q, ¬ regionW "bat" (b + 13) 4 q → σ₅ q = σ₄ q := setM_frame _ _ _ _ _ _
  have dat : ∀ {i j n m}, ¬ regionW "bat" i n (.mem "data" (j + m)) := by simp [regionW_mem]
  have r₂ : RepPt g1 "bat" (b + 1) k.rhs σ₂ := RepPt.copy (hKR.frame f₁ fun _ _ => dat)
  have r₃ : RepPt g1 "bat" (b + 5) k.lhs σ₃ :=
    RepPt.copy ((hKL.frame f₁ fun _ _ => dat).frame f₂ fun _ _ => dat)
  have r₄ : RepPt g1 "bat" (b + 9) AR σ₄ :=
    RepPt.copy (((hAR.frame f₁ fun _ _ => dat).frame f₂ fun _ _ => dat).frame f₃ fun _ _ => dat)
  have r₅ : RepPt g1 "bat" (b + 13) AL σ₅ :=
    RepPt.copy ((((hAL.frame f₁ fun _ _ => dat).frame f₂ fun _ _ => dat).frame f₃
      fun _ _ => dat).frame f₄ fun _ _ => dat)
  -- the hash
  have hα := batchAlpha_word hk hc k.lhs k.rhs AL AR (fun j => σ₅ (.mem "bat" (b + j)))
    (by
      show σ₅ (.mem "bat" (b + 0)) = _
      rw [f₅ _ (by simp only [regionW_mem]; omega), f₄ _ (by simp only [regionW_mem]; omega),
        f₃ _ (by simp only [regionW_mem]; omega), f₂ _ (by simp only [regionW_mem]; omega)]
      simp [h₁, Store.set])
    (fun j hj => by
      rw [← r₂ j hj, ← Nat.add_assoc, f₅ _ (by simp only [regionW_mem]; omega),
        f₄ _ (by simp only [regionW_mem]; omega), f₃ _ (by simp only [regionW_mem]; omega)])
    (fun j hj => by
      rw [← r₃ j hj, ← Nat.add_assoc, f₅ _ (by simp only [regionW_mem]; omega),
        f₄ _ (by simp only [regionW_mem]; omega)])
    (fun j hj => by
      rw [← r₄ j hj, ← Nat.add_assoc, f₅ _ (by simp only [regionW_mem]; omega)])
    (fun j hj => by rw [← r₅ j hj, ← Nat.add_assoc])
  refine ⟨σ₅, ?_, fun q hq => ?_⟩
  · have hm : (Midfall.Ir.Op2.eval .mod (env.keccakOf (Midfall.Ir.Bytes.wordsBytes
        (fun j => σ₅ (.mem "bat" (b + j))) 17)) rW) =
        env.keccakOf (Midfall.Ir.Bytes.wordsBytes (fun j => σ₅ (.mem "bat" (b + j))) 17) % rW :=
      ite_eq_right (by decide)
    set w := env.keccakOf (Midfall.Ir.Bytes.wordsBytes
      (fun j => σ₅ (.mem "bat" (b + j))) 17) % rW with hw
    have hrW : look W "r" = some rW := by simp [hW, Midfall.Ir.look_cons, hr]
    unfold batchHashC
    simp only [toACodeL]
    refine (semL_cons_next _ (V' := W) (σ' := σ) rfl).trans ?_
    refine (semL_cons_next _ (V' := W) (σ' := σ₁) rfl).trans ?_
    refine (semL_cons_next _ (copyTo_sem C env ω W σ₁ _ _ _ _ 1 0)).trans ?_
    refine (semL_cons_next _ (copyTo_sem C env ω W σ₂ _ _ _ _ 1 0)).trans ?_
    refine (semL_cons_next _ (copyTo_sem C env ω W σ₃ _ _ _ _ 0 4)).trans ?_
    refine (semL_cons_next _ (copyTo_sem C env ω W σ₄ _ _ _ _ 0 4)).trans ?_
    refine (semL_cons_next _ (V' := ("acc_pair_alpha", w) :: W) (σ' := σ₅) ?_).trans ?_
    · simp only [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
        Midfall.Ir.AExpr.eval, hrW, Option.getD_some]
      rw [← hm]
      rfl
    rw [← hα]
    exact (semL_cons_next _ (fixAlpha_sem C env ω W σ₅ w)).trans rfl
  · have hs : ∀ {i n}, b ≤ i → i + n ≤ b + 17 → ¬ regionW "bat" i n q :=
      fun h1 h2 h => hq (regionW_sub h h1 h2)
    rw [f₅ q (hs (by omega) (by omega)), f₄ q (hs (by omega) (by omega)),
      f₃ q (hs (by omega) (by omega)), f₂ q (hs (by omega) (by omega)),
      f₁ q (hs (by omega) (by omega))]

/-- **The batching computes `batchT`.** It never rejects.

    Reading: with an accumulator, the two points at `PAIRING_LHS_MPTR`, `PAIRING_RHS_MPTR` become
    `KL + α·AL` and `KR + α·AR`, with `α` hashed from the four points **before** either changes.
    Without an accumulator the code is empty and `batchT` is the identity.

    The accumulator's points are read from `data`, not checked again: that they are group elements
    is part of `RepAcc`, which the accumulator's check gives. -/
theorem batch_refines (C : Ctx) (env : ExecEnv) (H : Halo2.Hash) (p : Plan)
    (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (hk : KeccakIs env H) (site : ℕ) :
    RefinesIn (batchW p) (RepBatchIn g1 p) (RepPair g1 p)
      (fun a => some (batchT (p := r) H g1 a.1 a.2))
      (semL C env (Oracle.ordinary Pc) (batchC p site)) := by
  rintro ⟨a, k⟩ V σ ⟨hs, hr⟩ ⟨hi, hA, hK⟩
  dsimp only at hi hA hK ⊢
  cases a with
  | none =>
      have hn : p.acc.isSome = false := by rw [← hi]; rfl
      refine ⟨σ, ?_, hK, fun _ _ => rfl⟩
      simp [batchC, hn, semL]
  | some a =>
      obtain ⟨AL, AR⟩ := a
      have hn : p.acc.isSome = true := by rw [← hi]; rfl
      set b := lowIx p.layout.low p.layout.pairingBatchStart with hb
      set α : Fr r := batchAlpha (p := r) H g1 k.lhs k.rhs AL AR with hα
      -- the places of the four points
      have iL := openIx_word p .pairingLhs
      have iR := openIx_word p .pairingRhs
      have iAL : slotIx p .accLhs = p.layout.userChallenges + 18 := by
        show (p.addresses.challengeMptr + 32 * p.layout.userChallenges + 32 * 18 -
          p.addresses.challengeMptr) / 32 = _
        omega
      simp only [Midfall.Ir.OpeningWord.entry] at iL iR
      -- the hash
      obtain ⟨σ₁, e₁, f₁⟩ := batchHash_sem hc C env (Oracle.ordinary Pc) H hk p V σ AL AR k hr hA hK
      set W : Vars := ("acc_pair_alpha", wd α) ::
        ("batch_ptr", BitVec.ofNat 256 p.pairing.batchPtr) :: V with hW
      have hsW : look W "success" = some 1 := by simp [hW, Midfall.Ir.look_cons, hs]
      have hαW : look W "acc_pair_alpha" = some (wd α) := by simp [hW, Midfall.Ir.look_cons]
      have dat : ∀ {i j n m}, ¬ regionW "bat" i n (.mem "data" (j + m)) := by simp [regionW_mem]
      -- the right side
      obtain ⟨σ₂, e₂, r₂, f₂⟩ := foldAcc_sem hP hH hc C env W σ₁ b
        (Midfall.Ir.pairingRhsSlot p.pairing.challengeMptr p.pairing.thetaMptr)
        (Midfall.Ir.accRhsSlot p.pairing.challengeMptr p.pairing.thetaMptr) [] site k.rhs AR α
        hsW hαW (hK.2.frame f₁ fun _ _ => dat) (hA.2.frame f₁ fun _ _ => dat)
      change RepPt g1 "data" (p.opening.ix .pairingRhs) _ σ₂ at r₂
      change ∀ q, ¬ (regionW "bat" b 8 q ∨ regionW "data" (p.opening.ix .pairingRhs) 4 q) → _ at f₂
      -- the left side: its two points are still there
      have hL₂ : RepPt g1 "data" (p.opening.ix .pairingLhs) k.lhs σ₂ :=
        (hK.1.frame f₁ fun _ _ => dat).frame f₂ fun j hj => by
          simp only [regionW_mem]; simp; omega
      have hAL₂ : RepPt g1 "data" (slotIx p .accLhs) AL σ₂ :=
        (hA.1.frame f₁ fun _ _ => dat).frame f₂ fun j hj => by
          simp only [regionW_mem]; simp; omega
      obtain ⟨σ₃, e₃, r₃, f₃⟩ := foldAcc_sem hP hH hc C env W σ₂ b
        (Midfall.Ir.pairingLhsSlot p.pairing.challengeMptr p.pairing.thetaMptr)
        (Midfall.Ir.accLhsSlot p.pairing.challengeMptr p.pairing.thetaMptr) [] (site + 2) k.lhs AL α
        hsW hαW hL₂ hAL₂
      change RepPt g1 "data" (p.opening.ix .pairingLhs) _ σ₃ at r₃
      change ∀ q, ¬ (regionW "bat" b 8 q ∨ regionW "data" (p.opening.ix .pairingLhs) 4 q) → _ at f₃
      refine ⟨σ₃, ?_, ⟨r₃, ?_⟩, fun q hq => ?_⟩
      · have hc' : batchC p site = [(Midfall.Ir.accBatchPC p.pairing site).toACode] := by
          simp [batchC, hn]
        rw [hc', semL_single, accBatchPC_split]
        simp only [Midfall.Ir.ACode.sem]
        refine (congrArg (Midfall.Ir.blockRes V) ((semL_append_next _ e₁).trans
          ((semL_append_next _ e₂).trans e₃))).trans ?_
        rw [blockRes_next, hW, restoreV_two]
      · exact r₂.frame f₃ fun j hj => by simp only [regionW_mem]; simp; omega
      · have h17 : ¬ regionW "bat" b 17 q := fun h => hq ⟨hn, .inl h⟩
        have h8 : ¬ regionW "bat" b 8 q :=
          fun h => h17 (regionW_sub h (by omega) (by omega))
        rw [f₃ q fun h => h.elim h8 fun h => hq ⟨hn, .inr (.inl h)⟩,
          f₂ q fun h => h.elim h8 fun h => hq ⟨hn, .inr (.inr h)⟩, f₁ q h17]

end

/-- **The batching writes no word of the key**, so every fact about the words of `vk` survives it.
    Proved here: the slots of `batchW` are in the regions `bat` and `data`. -/
theorem batch_stable_vk (p : Plan) (R : Store → Prop)
    (hR : ∀ σ σ' : Store, (∀ j, σ' (.mem "vk" j) = σ (.mem "vk" j)) → R σ → R σ') :
    Stable (batchW p) R := by
  intro σ σ' hf h
  refine hR σ σ' (fun j => hf _ ?_) h
  rintro ⟨-, ⟨i, -, hi⟩ | ⟨i, -, hi⟩ | ⟨i, -, hi⟩⟩ <;> · injection hi with h1 _; revert h1; decide

end Midfall.Proofs.Algebra.Stages
