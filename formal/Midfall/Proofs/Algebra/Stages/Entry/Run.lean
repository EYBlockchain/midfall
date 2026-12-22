import Midfall.Proofs.Algebra.Stages.GarbageCode
import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Payload

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Run: the code before the sections

## Purpose
Before its first section the contract checks the head of the calldata, the free-memory pointer (in
the raised layout), the code of its key contract, the header of the key, and the length of the
calldata; and it copies the key into memory. This file evaluates that code on every calldata. Layer:
algebra (SPEC §10), part 1, group WE of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `Entry.guard_if`: a guard that reverts, as an `if`.
* `Entry.head_run`, `Entry.pointer_run`: the head words, and the pointer to free memory.
* `Entry.copy_run`, `Entry.header_run`, `Entry.lengths_run`: the key's copy, the checks of its
  header, and the checks of the calldata's lengths.
* `entry_run`: **the code before the sections goes on exactly on the calldata of the right shape,
  with the pointer in its place, and then the key is in memory** (`EntrySplit`).

## Proof strategy
The code has no loop and no call, so its meaning is computed. Each guard becomes an `if` on a
proposition about the calldata; the conjunction of the propositions is `ShapeOk` and the bound on
the pointer. The checks on the key contract hold because the contract is linked to it: the length by
`payload_length`, the hash by the field `Assembled.hash`. The seven checks of the header compare a
number with itself.

## Assumptions
The contract is assembled from the plan (`Assembled`) and linked to its key contract (`Linked`):
hypotheses of the statement.

## Not covered
What the words of the key are: `Entry/Key.lean`.

## References
Template: `contracts/Halo2Verifier.sol:75-77`, `partials/verifier/VkLoading.yul`;
`Midfall/Ir/Blocks/Shell.lean`, `Midfall/Ir/Blocks/VkLoad.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientSection)

namespace Entry

variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-! ### Guards and comparisons -/

/-- The conjunction of two comparisons, as words. -/
theorem b2w_and (a b : Bool) : b2w a &&& b2w b = b2w (a && b) := by
  cases a <;> cases b <;> decide

/-- `iszero` of a comparison is the comparison's negation. -/
theorem b2w_not (a : Bool) : b2w (decide (b2w a = 0)) = b2w (!a) := by
  cases a <;> decide

/-- **A guard that reverts, as an `if`**: if the condition of the guard is the word of "not `P`",
    the code goes on when `P` holds and is rejected when it does not. -/
theorem guard_if {P : Prop} [Decidable P] {e : AExpr} {q : List ACode} {V : Vars} {σ : Store}
    (h : e.eval env V σ = b2w (!decide P)) : semL C env ω (.ifNZ e [.revert0] :: q) V σ =
      if P then semL C env ω q V σ else .reject := by
  by_cases hP : P
  · have h0 : e.eval env V σ = 0 := by rw [h]; simp [hP, b2w]
    simp only [semL, ACode.sem, h0, hP, ne_eq, not_true_eq_false, ite_false, ite_true]
  · have h0 : e.eval env V σ ≠ 0 := by rw [h]; simp [hP, b2w]
    simp only [semL, ACode.sem, h0, hP, ne_eq, not_false_eq_true, ite_false, ite_true, blockRes]

/-- The variable on top of the list is read back. -/
theorem look_top (x : String) (v : U256) (V : Vars) : (look ((x, v) :: V) x).getD 0 = v := by
  simp [look]

/-! ### The first block -/

/-- **The guard on the two head words**: the first block goes on, with nothing changed, exactly if
    the proof and the public inputs are where the contract reads them. `n` is the position of the
    number of public inputs. -/
theorem head_run {n : ℕ} (hn : 4 ≤ n) (V : Vars) (σ : Store) :
    semL C env ω (toACodeL (abiGuardPC n)) V σ =
      if wordFrom env.calldata 0x04 = 0x40 ∧
        wordFrom env.calldata 0x24 = BitVec.ofNat 256 (n - 4) then .next V σ else .reject := by
  have hs : BitVec.ofNat 256 n - BitVec.ofNat 256 4 = BitVec.ofNat 256 (n - 4) := by
    conv_lhs => rw [show n = (n - 4) + 4 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [abiGuardPC_toACode]
  refine guard_if ?_
  simp only [AExpr.eval, Op1.eval, Op2.eval, hs, b2w_and, b2w_not, Bool.decide_and]
  rfl

/-! ### The pointer -/

/-- **The guard on the free-memory pointer**: nothing in the pinned layout; in the raised one the
    code goes on exactly if the pointer is not above the first address that the generated code
    uses. `hs`: the slot `fmp` holds the pointer. -/
theorem pointer_run {mode : LayoutMode} {q : List ACode} {V : Vars} {σ : Store} {fmp : U256}
    (hs : mode = .raised → σ (.mem "fmp" 0) = fmp) :
    semL C env ω (toACodeL (Midfall.Gen.guardPC mode) ++ q) V σ =
      if mode = .raised → fmp.toNat ≤ lowBase mode then semL C env ω q V σ else .reject := by
  cases mode with
  | pin => rw [ite_eq_left (fun h => by cases h)]; rfl
  | raised =>
    have h : semL C env ω (.ifNZ (.op2 .gt (.load (.lit 0x40) "fmp" 0)
        (.lit (lowBase .raised))) [.revert0] :: q) V σ =
        if fmp.toNat ≤ lowBase .raised then semL C env ω q V σ else .reject := by
      refine guard_if ?_
      simp only [AExpr.eval, Op2.eval, hs rfl]
      congr 1
      rw [BitVec.ult, Yul.toNat_ofNat_lt (by decide)]
      simp only [← decide_not, not_le]
    refine h.trans ?_
    by_cases hf : fmp.toNat ≤ lowBase .raised
    · rw [ite_eq_left hf, ite_eq_left fun _ => hf]
    · rw [ite_eq_right hf, ite_eq_right fun h => hf (h rfl)]

/-! ### The key's block -/

/-- **The check and the copy of the key**: the key contract has the pinned length and hash, so the
    code goes on, and the region `vk` holds the payload. -/
theorem copy_run {vkA words codehash : ℕ} {q : List ACode} {V : Vars} {σ : Store}
    {pay : List UInt8} (hr : C.L.rom = some ⟨"vk", "vk", pay.toArray⟩)
    (hl : pay.length = 32 * words)
    (hc : env.extCodeOf ((look V "vk").getD 0) = 0xfe :: pay)
    (hh : BitVec.ofNat 256 codehash = env.keccakOf (0xfe :: pay)) :
    semL C env ω (toACodeL (vkKeyPC vkA words codehash) ++ q) V σ =
      semL C env ω q V (Store.setCd σ "vk" 0 words 0 pay) := by
  have h1 : ∀ q, semL C env ω (.ifNZ (.op1 .iszero (.op2 .and
        (.op2 .eq (.ext .size (.var "vk")) (.lit (32 * words + 1)))
        (.op2 .eq (.ext .hash (.var "vk")) (.lit codehash)))) [.revert0] :: q) V σ =
      if True then semL C env ω q V σ else .reject := by
    intro q
    refine guard_if ?_
    have e1 : (0xfe :: pay).length = 32 * words + 1 := by rw [List.length_cons, hl]
    have e2 : YulSemantics.EVM.projectedCodeHash env env.balanceOf ((look V "vk").getD 0) =
        env.keccakOf (0xfe :: pay) := by
      unfold YulSemantics.EVM.projectedCodeHash
      rw [hc, ite_eq_right (fun h => by simp at h)]
    simp only [AExpr.eval, Op1.eval, Op2.eval, ExtOp.eval, hc, e1, e2, hh, b2w_and, b2w_not,
      decide_true, Bool.and_self]
  rw [vkKeyPC_toACode, List.cons_append]
  refine (h1 _).trans ?_
  rw [ite_eq_left trivial, List.cons_append, List.nil_append]
  simp only [semL, ACode.sem, hr, Rom.bytes]

/-- **The seven checks of the header** compare each number with itself: the code goes on with
    `success` still 1. -/
theorem header_run (P : VkLoadPlan) {q : List ACode} {V : Vars} {σ : Store} :
    semL C env ω (toACodeL (vkHeaderPC P) ++ q) (("success", 1) :: V) σ =
      semL C env ω q (("success", 1) :: V) σ := by
  have h1 : ∀ (i w : ℕ) (q : List ACode),
      semL C env ω (headerEqP P i w :: q) (("success", 1) :: V) σ =
        semL C env ω q (("success", 1) :: V) σ := by
    intro i w q
    simp only [semL, headerEqP, ACode.sem, AExpr.eval, Op2.eval, look_top, decide_true, vset,
      ite_true]
    rfl
  have h2 : ∀ q : List ACode, semL C env ω (requireSuccessP :: q) (("success", 1) :: V) σ =
      semL C env ω q (("success", 1) :: V) σ := by
    intro q
    refine (guard_if (P := True) ?_).trans (ite_eq_left trivial)
    simp only [AExpr.eval, Op1.eval, look_top]
    decide
  rw [vkHeaderPC_toACode]
  simp only [List.cons_append, List.nil_append, h1, h2]

/-- **The three checks on the calldata's lengths**: the code goes on, with `success` still 1,
    exactly if the proof's length, the number of public inputs and the size of the calldata are the
    plan's. -/
theorem lengths_run (P : VkLoadPlan) {V : Vars} {σ : Store} (hc : P.proofLenC < 2 ^ 256)
    (hn : P.numInstanceC < 2 ^ 256) (hi : P.instanceC + 32 * P.numInstances < 2 ^ 256)
    (hl : env.calldata.length < 2 ^ 256) :
    semL C env ω (toACodeL (vkAbiPC P)) (("success", 1) :: V) σ =
      if (wordFrom env.calldata P.proofLenC = BitVec.ofNat 256 P.proofLen ∧
        wordFrom env.calldata P.numInstanceC = BitVec.ofNat 256 P.numInstances) ∧
        env.calldata.length = P.instanceC + 32 * P.numInstances
      then .next (("success", 1) :: V) σ else .reject := by
  have hw : (1 : U256) = b2w true := rfl
  have e1 : ∀ (b : Bool) (e : AExpr) (q : List ACode),
      semL C env ω (.assign "success" (.op2 .and (.var "success") e) :: q)
        (("success", b2w b) :: V) σ =
      semL C env ω q (("success", b2w b &&& e.eval env (("success", b2w b) :: V) σ) :: V) σ := by
    intro b e q
    simp only [semL, ACode.sem, AExpr.eval, Op2.eval, vset, ite_true, look_top]
  have e2 : ∀ (b : Bool), semL C env ω [requireSuccessP] (("success", b2w b) :: V) σ =
      if b = true then .next (("success", b2w b) :: V) σ else .reject := by
    intro b
    refine guard_if ?_
    simp only [AExpr.eval, Op1.eval, look_top, b2w_not, Bool.decide_eq_true]
  rw [vkAbiPC_toACode, hw]
  simp only [e1, AExpr.eval, Op2.eval, Yul.toNat_ofNat_lt hc, Yul.toNat_ofNat_lt hn, b2w_and, e2]
  by_cases h : (wordFrom env.calldata P.proofLenC = BitVec.ofNat 256 P.proofLen ∧
      wordFrom env.calldata P.numInstanceC = BitVec.ofNat 256 P.numInstances) ∧
      env.calldata.length = P.instanceC + 32 * P.numInstances
  · have hs : BitVec.ofNat 256 env.calldata.length =
        BitVec.ofNat 256 P.instanceC + BitVec.ofNat 256 (32 * P.numInstances) := by
      rw [h.2, BitVec.ofNat_add]
    rw [ite_eq_left h]
    simp only [h.1.1, h.1.2, hs, decide_true, Bool.and_self, ite_true]
  · rw [ite_eq_right h, ite_eq_right]
    intro hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, true_and, ← BitVec.ofNat_add,
      Yul.ofNat_inj_lt hl hi] at hb
    exact h ⟨⟨hb.1.1.symm, hb.1.2.symm⟩, hb.2⟩

end Entry

open Entry

variable {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
  {Q : QuotientSection} {codehash : ℕ} {A : Artifacts}

/-- **The code before the key's block, and the key's block**, from the variables that the shell
    leaves: it ends at the sections with the variables `entryV` and the key in memory, or rejects.
    The condition is what `ShapeOk` says beyond the head words, and the bound on the pointer. -/
theorem Entry.main_run (hA : Assembled H I z p c Q codehash A) {W : ExecEnv} (hl : Linked A W)
    (Pc : Precompiles) (fmp v : U256) {cd : Bytes} (hs : cd.size < 2 ^ 256) :
    semL A.ctx (callEnv W H v cd) (.ordinary Pc) A.code (Shell.entryVars W)
        (Shell.entryStore A.ctx.L fmp) =
      if I.render.layout = .raised → fmp.toNat ≤ lowBase I.render.layout then
        (if (wordFrom cd.data.toList 0x44 = BitVec.ofNat 256 p.layout.proofLen ∧
            wordFrom cd.data.toList p.layout.numInstanceCptr = BitVec.ofNat 256 p.ni) ∧
            cd.data.toList.length = p.layout.instanceCptr + 32 * p.ni then
          semL A.ctx (callEnv W H v cd) (.ordinary Pc) (restC p Q) (entryV W) (entryS A fmp p)
        else .reject)
      else .reject := by
  have hb := calldata_bound hA
  have hi : p.layout.instanceCptr = p.layout.numInstanceCptr + 32 := rfl
  obtain ⟨name, K, hK, hpay⟩ := hA.key
  have hin : p.input.render.layout = I.render.layout := by rw [(checked_of_plan hA.plan).input]
  have hf : I.render.layout = .raised →
      Shell.entryStore A.ctx.L fmp (.mem "fmp" 0) = fmp := by
    intro h
    show YulSemantics.EVM.loadWord (Shell.entryMemory fmp) (A.ctx.L.addr "fmp" 0) = fmp
    rw [Layout.addr, hA.fmp h]
    exact Midfall.Proofs.Yul.Word.loadWord_storeWord_same _ _ _
  have hlk : (look (("success", (1 : U256)) :: ("r", rW) :: Shell.entryVars W) "vk").getD 0 =
      W.immutable vkImmutableWord := rfl
  rw [hA.code, main_code, entryC, hin, List.append_assoc, pointer_run hf]
  refine if_congr Iff.rfl ?_ rfl
  -- The two variables, then the key's block.
  have h0 : ∀ q V σ, semL A.ctx (callEnv W H v cd) (.ordinary Pc)
      (toACodeL rAndSuccessPC ++ q) V σ = semL A.ctx (callEnv W H v cd) (.ordinary Pc) q
        (("success", 1) :: ("r", rW) :: V) σ := fun _ _ _ => rfl
  rw [List.append_assoc, h0]
  have hbk : semL A.ctx (callEnv W H v cd) (.ordinary Pc)
      (toACodeL (vkKeyPC p.layout.vkMptr p.layout.payloadWords codehash) ++
        toACodeL (vkHeaderPC (p.keyLoad codehash c.certHash)) ++
        toACodeL (vkAbiPC (p.keyLoad codehash c.certHash)))
      (("success", 1) :: ("r", rW) :: Shell.entryVars W) (Shell.entryStore A.ctx.L fmp) =
      if (wordFrom cd.data.toList 0x44 = BitVec.ofNat 256 p.layout.proofLen ∧
          wordFrom cd.data.toList p.layout.numInstanceCptr = BitVec.ofNat 256 p.ni) ∧
          cd.data.toList.length = p.layout.instanceCptr + 32 * p.ni
      then .next (entryV W) (entryS A fmp p) else .reject := by
    rw [List.append_assoc, copy_run hA.rom (by rw [hpay]; exact payload_length hK)
      (by rw [hlk]; exact hl.code) hA.hash, header_run]
    exact lengths_run (p.keyLoad codehash c.certHash) (by show (68 : ℕ) < 2 ^ 256; decide)
      (by show p.layout.numInstanceCptr < _; omega) hb
      (by show cd.data.toList.length < _; rw [toList_length]; exact hs)
  show semL _ _ _ ((vkLoadPC (p.keyLoad codehash c.certHash)).toACode :: restC p Q) _ _ = _
  rw [vkLoadPC_toACode]
  simp only [semL, ACode.sem]
  rw [show (p.keyLoad codehash c.certHash).vkA = p.layout.vkMptr from rfl,
    show (p.keyLoad codehash c.certHash).words = p.layout.payloadWords from rfl,
    show (p.keyLoad codehash c.certHash).codehash = codehash from rfl, hbk]
  split_ifs <;> rfl

/-- **The first block, the guard, the key's check and load, on every calldata.**

    In words: let the contract be assembled from the plan and linked to its key contract. Run it on
    any calldata below `2^256` bytes. If the calldata has the shape of an encoding and, in the
    raised layout, the free-memory pointer is not above the layout's first address, the run is the
    run of the sections (`restC`) from the variables `entryV` and the store `entryS`, which holds
    the key. Otherwise the calldata is rejected.

    One statement for both layouts and both halves of the proof: completeness uses the first case;
    that garbage is rejected uses that an accepted calldata is not in the second. -/
theorem entry_run (hA : Assembled H I z p c Q codehash A) {W : ExecEnv} (hl : Linked A W)
    (Pc : Precompiles) : EntrySplit H I p Q A W Pc := by
  intro fmp v cd hs
  rw [show I.layoutBase = lowBase I.render.layout from rfl]
  have hr : runOn A fmp W Pc H v cd =
      if wordFrom cd.data.toList 0x04 = 0x40 ∧ wordFrom cd.data.toList 0x24 =
          BitVec.ofNat 256 (p.layout.numInstanceCptr - 4) then
        semL A.ctx (callEnv W H v cd) (.ordinary Pc) A.code (Shell.entryVars W)
          (Shell.entryStore A.ctx.L fmp)
      else .reject := by
    rw [runOn, dite_eq_left hs]
    unfold Meaning.run
    rw [callEnv_eq, hA.headCode]
    dsimp only
    rw [head_run (by show 4 ≤ 100 + p.layout.proofLen; omega)]
    show (match (if wordFrom cd.data.toList 0x04 = 0x40 ∧ wordFrom cd.data.toList 0x24 =
      BitVec.ofNat 256 (p.layout.numInstanceCptr - 4) then Res.next _ _ else Res.reject) with
      | .next _ σ => _ | r => r) = _
    split_ifs <;> rfl
  rw [hr, main_run hA hl Pc fmp v hs]
  constructor
  · intro ho hp
    rw [ite_eq_left ⟨ho.proofHead, ho.instHead⟩, ite_eq_left hp,
      ite_eq_left ⟨⟨ho.proofLen, ho.ni⟩, ho.size⟩]
  · intro hn
    by_cases h1 : wordFrom cd.data.toList 0x04 = 0x40 ∧ wordFrom cd.data.toList 0x24 =
        BitVec.ofNat 256 (p.layout.numInstanceCptr - 4)
    · rw [ite_eq_left h1]
      by_cases h2 : I.render.layout = .raised → fmp.toNat ≤ lowBase I.render.layout
      · rw [ite_eq_left h2, ite_eq_right]
        exact fun h3 => hn ⟨⟨h3.2, h1.1, h1.2, h3.1.1, h3.1.2⟩, h2⟩
      · rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

end Midfall.Proofs.Algebra.Stages
