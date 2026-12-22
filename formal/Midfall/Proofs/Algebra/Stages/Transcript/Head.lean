import Midfall.Proofs.Algebra.Stages.Transcript.Steps

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Head: the public data

## Purpose
The first part of the transcript section absorbs the key's digest, the committed instance (the
identity point), the number of public inputs and the public inputs, and declares the proof cursor.
This file proves that it does the typed step `headT`. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `headVars`, `headStore`: the variables and the store after `j` public inputs.

## Main statements
* `head_sem`: the meaning of the code when every public input is below `r`.
* `head_walk`: **the code computes `headT`, and ends at the first cut of the walk**.

## Proof strategy
The instance loop by `forIter_inv` with explicit variables and store (`head_iter`); the rest of the
code is straight-line. Then the buffer word by word (`headStore_at`) against the bytes that `headT`
absorbs: the digest, 128 zero bytes (`G1CodecLaws.toEip_one`), the number, the public inputs.

`Midfall.Examples.instBlockP_sem` is the meaning of the instance block for public inputs that may
fail the check. It is in a file of examples, which the library does not import; the case needed
here, where `success` stays 1, is shorter.

## Assumptions
None. `TrCtx` is a hypothesis.

## Not covered
Public inputs that are not below `r`: `Stages/Garbage/ParseParts.lean`.

## References
`Midfall/Ir/Blocks/Transcript/Absorb.lean` (the code); template
`templates/partials/verifier/TranscriptProofParser.yul:19-94`; Rust
`proofs/src/plonk/verifier.rs:69-102`; docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes

/-! ### The code -/

/-- The variables at the head of iteration `j` of the instance loop. `b` is the address behind the
    number of public inputs in the buffer. -/
def headVars (V : Vars) (b n c j : ℕ) : Vars :=
  ("instance_cptr_end", BitVec.ofNat 256 c + BitVec.ofNat 256 (32 * n)) ::
  ("instance_cptr", BitVec.ofNat 256 (c + 32 * j)) :: ("buf_len", BitVec.ofNat 256 (b + 32 * j)) ::
  V

/-- The store after the public data up to public input `j`: the key's digest, 128 zero bytes, the
    number of public inputs, the public inputs. -/
def headStore (cd : List UInt8) (σ : Store) (n c : ℕ) : ℕ → Store
  | 0 => ((((((σ.set (.mem "tr" 0) (σ (.mem "vk" 0))).set (.mem "tr" 1) 0).set (.mem "tr" 2) 0).set
      (.mem "tr" 3) 0).set (.mem "tr" 4) 0).set (.mem "tr" 5) (BitVec.ofNat 256 n))
  | k + 1 => (headStore cd σ n c k).set (.mem "tr" (6 + k)) (wordFrom cd (c + 32 * k))

/-- One iteration of the instance loop when the public input is below `r` and no check has failed:
    `success` stays 1. -/
theorem head_iter (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b n c j : ℕ)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    (hs : look V "success" = some 1) (hr : look V "r" = some rW) (hc : c + 32 * j < 2 ^ 256)
    (hw : (wordFrom env.calldata (c + 32 * j)).ult rW = true) :
    iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP 5 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ)) j
      (headVars V b n c j) (headStore env.calldata σ n c j) =
    .next (headVars V b n c (j + 1)) (headStore env.calldata σ n c (j + 1)) := by
  have m0 : (c + 32 * j) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936
      = c + 32 * j := Nat.mod_eq_of_lt (by omega)
  have hv : vset V "success" 1#256 = V := vset_self V "success" 1 hs
  have hb : b2w true = 1#256 := rfl
  have e : ∀ q : ℕ, BitVec.ofNat 256 (q + 32 * j) + 32#256 =
      BitVec.ofNat 256 (q + 32 * (j + 1)) := by
    intro q
    rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.ofNat_add_ofNat]
    congr 1
  simp [iterStep, blockRes, semL, ACode.sem, instBodyP, instPostP, cwI, hF, fnEnv, vsetMany,
    headVars, look_cons, AExpr.eval, Op2.eval, restoreV, hs, hr, m0, hw, hb, hv,
    headStore, vset, PFn.sig, commonWordPF, e]

/-- The statements in front of the instance block: the key's digest and 128 zero bytes. -/
theorem head_start (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (vA tm : ℕ)
    (hh : TranscriptHelpers C tm) :
    semL C env ω (toACodeL (headPC vA tm ++ [idAbsorbPC 1])) V σ = .next
      (("buf_len", BitVec.ofNat 256 (tm + 160)) :: V)
      (((((σ.set (.mem "tr" 0) (σ (.mem "vk" 0))).set (.mem "tr" 1) 0).set (.mem "tr" 2) 0).set
        (.mem "tr" 3) 0).set (.mem "tr" 4) 0) := by
  simp [headPC, idAbsorbPC, toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval,
    Op2.eval, look_cons, tiI, cwI, hh.init, hh.word, fnEnv, vsetMany, vset, PFn.sig, commonWordPF,
    transcriptInitPF, blockRes, restoreV]
  rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl,
    show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.ofNat_add_ofNat,
    BitVec.ofNat_add_ofNat]

/-- **The instance block, exactly**, when every public input is below `r` and no check has failed.
    `Midfall.Examples.instBlockP_sem` says what it does in general. -/
theorem head_block (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (tm n c : ℕ)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    (hs : look V "success" = some 1) (hr : look V "r" = some rW) (hc : c + 32 * n < 2 ^ 256)
    (hw : ∀ j < n, (wordFrom env.calldata (c + 32 * j)).ult rW = true) :
    (instBlockP n c 5).sem C env ω (("buf_len", BitVec.ofNat 256 (tm + 160)) :: V)
      (((((σ.set (.mem "tr" 0) (σ (.mem "vk" 0))).set (.mem "tr" 1) 0).set (.mem "tr" 2) 0).set
        (.mem "tr" 3) 0).set (.mem "tr" 4) 0) =
      .next (("buf_len", BitVec.ofNat 256 (tm + 32 * (6 + n))) :: V)
        (headStore env.calldata σ n c n) := by
  obtain ⟨V', σ', hl, rfl, rfl⟩ := forIter_inv
    (iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP 5 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ)))
    (fun j W τ => W = headVars V (tm + 192) n c j ∧ τ = headStore env.calldata σ n c j) n 0
    (fun j _ hj W τ ⟨h1, h2⟩ => ⟨_, _, by
      rw [h1, h2, head_iter C env ω V σ _ _ _ j hF hs hr (by omega) (hw j (by omega))],
      rfl, rfl⟩) _ _ ⟨rfl, rfl⟩
  rw [Nat.zero_add] at hl
  have h1 : (ACode.call false ["buf_len"] "common_word" [av "buf_len", al n] (cwI 5)).sem C env ω
      (("buf_len", BitVec.ofNat 256 (tm + 160)) :: V)
      (((((σ.set (.mem "tr" 0) (σ (.mem "vk" 0))).set (.mem "tr" 1) 0).set (.mem "tr" 2) 0).set
        (.mem "tr" 3) 0).set (.mem "tr" 4) 0) =
      .next (("buf_len", BitVec.ofNat 256 (tm + 192)) :: V) (headStore env.calldata σ n c 0) := by
    simp [semL, ACode.sem, AExpr.eval, Op2.eval, look_cons, cwI, hF, fnEnv, vsetMany, vset, PFn.sig,
      commonWordPF, blockRes, restoreV, headStore]
    rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.ofNat_add_ofNat]
  have h2 : (ACode.forN n [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
      (.op2 .lt (av "instance_cptr") (av "instance_cptr_end")) instPostP (instBodyP 5)).sem C env ω
      (("instance_cptr", BitVec.ofNat 256 c) :: ("buf_len", BitVec.ofNat 256 (tm + 192)) :: V)
      (headStore env.calldata σ n c 0) =
      .next (("instance_cptr", BitVec.ofNat 256 (c + 32 * n)) ::
        ("buf_len", BitVec.ofNat 256 (tm + 192 + 32 * n)) :: V)
        (headStore env.calldata σ n c n) := by
    have hl' := congrArg (blockRes (("instance_cptr", BitVec.ofNat 256 c) ::
      ("buf_len", BitVec.ofNat 256 (tm + 192)) :: V)) hl
    refine hl'.trans ?_
    simp [blockRes, restoreV, headVars]
  have h3 : look V "success" = some 1#256 := hs
  change blockRes _ (semL C env ω [_, _, _, _] _ _) = _
  rw [semL_cons_next _ h1, semL_cons_next _ (rfl : ACode.sem C env ω (.letE "instance_cptr" (al c))
    _ _ = .next _ _)]
  refine (congrArg _ (semL_cons_next _ h2)).trans ?_
  rw [show tm + 32 * (6 + n) = tm + 192 + 32 * n by omega]
  simp [semL, ACode.sem, AExpr.eval, Op1.eval, look_cons, h3, blockRes, restoreV, b2w]

/-- **The public data, exactly**, when every public input is below `r` and no check has failed: the
    buffer has the words of `headStore`, both cursors are declared, `success` is still 1. -/
theorem head_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (tp : TranscriptPlan) (hh : TranscriptHelpers C tp.transcriptMptr)
    (hs : look V "success" = some 1) (hr : look V "r" = some rW)
    (hc : tp.instanceCptr + 32 * tp.numInstances < 2 ^ 256)
    (hw : ∀ j < tp.numInstances,
      (wordFrom env.calldata (tp.instanceCptr + 32 * j)).ult rW = true) :
    semL C env ω (headCode tp) V σ = .next
      (("proof_cptr", BitVec.ofNat 256 tp.proofCptr) ::
        ("buf_len", BitVec.ofNat 256 (tp.transcriptMptr + 32 * (6 + tp.numInstances))) :: V)
      (headStore env.calldata σ tp.numInstances tp.instanceCptr tp.numInstances) := by
  have h : headCode tp = toACodeL (headPC tp.vkDigestMptr tp.transcriptMptr ++ [idAbsorbPC 1]) ++
      [instBlockP tp.numInstances tp.instanceCptr 5, .letE "proof_cptr" (al tp.proofCptr)] := rfl
  rw [h, semL_append_next _ (head_start C env ω V σ _ _ hh), semL_cons_next _
    (head_block C env ω V σ tp.transcriptMptr _ _ hh.word hs hr hc hw)]
  rfl

/-! ### The buffer -/

/-- The words of the buffer after the public data, and nothing else has changed. -/
theorem headStore_at (cd : List UInt8) (σ : Store) (n c : ℕ) : ∀ m,
    headStore cd σ n c m (.mem "tr" 0) = σ (.mem "vk" 0) ∧
    (∀ j < 4, headStore cd σ n c m (.mem "tr" (1 + j)) = 0) ∧
    headStore cd σ n c m (.mem "tr" 5) = BitVec.ofNat 256 n ∧
    (∀ j < m, headStore cd σ n c m (.mem "tr" (6 + j)) = wordFrom cd (c + 32 * j)) ∧
    ∀ k, ¬ TrW (6 + m) k → headStore cd σ n c m k = σ k
  | 0 => by
      refine ⟨by simp [headStore, Store.set], fun j hj => ?_, by simp [headStore, Store.set],
        fun j hj => absurd hj (by omega), fun k hk => ?_⟩
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [headStore, Store.set]
      · have h : ∀ j < 6, k ≠ .mem "tr" j := fun j hj e => hk ⟨j, by omega, e⟩
        simp [headStore, Store.set, h 0, h 1, h 2, h 3, h 4, h 5]
  | m + 1 => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := headStore_at cd σ n c m
      have hne : ∀ i, i ≠ 6 + m → headStore cd σ n c (m + 1) (.mem "tr" i) =
          headStore cd σ n c m (.mem "tr" i) := fun i hi => by simp [headStore, Store.set, hi]
      refine ⟨by rw [hne 0 (by omega), h1], fun j hj => by rw [hne _ (by omega), h2 j hj],
        by rw [hne 5 (by omega), h3], fun j hj => ?_, fun k hk => ?_⟩
      · by_cases h : j = m
        · subst h; simp [headStore, Store.set]
        · rw [hne _ (by omega), h4 j (by omega)]
      · rw [← h5 k fun ⟨j, hj, e⟩ => hk ⟨j, by omega, e⟩]
        simp only [headStore, Store.set]
        exact ite_eq_right fun e => hk ⟨6 + m, by omega, e⟩

/-! ### The typed walk -/

section Typed
variable {G : Type}

/-- Absorbing field elements one after the other absorbs their words. -/
theorem absorb_forM : ∀ (l : List (Fr r)) (s : Sponge (Fr r) G), ∃ s',
    (l.forM fun v => absorbT (frToInputBE v) : SpongeM (Fr r) G Unit).run s = some ((), s') ∧
      s'.rest = s.rest ∧
      s'.state.data.toList = s.state.data.toList ++ l.flatMap fun v => wordBytes (wd v)
  | [], s => ⟨s, rfl, rfl, by simp⟩
  | a :: l, s => by
      obtain ⟨s', h, h1, h2⟩ := absorb_forM l ⟨s.state ++ frToInputBE a, s.rest⟩
      refine ⟨s', ?_, h1, ?_⟩
      · exact h
      · rw [h2, append_toList, List.flatMap_cons, wordBytes_wd, List.append_assoc]

/-- The bytes of one word. -/
theorem wordsBytes_one (f : ℕ → U256) : wordsBytes f 1 = wordBytes (f 0) := by
  rw [wordsBytes_succ, show wordsBytes f 0 = [] by simp [wordsBytes], List.nil_append]

/-- 128 zero bytes are four zero words. -/
theorem zeros_128 : (natToBytesBE 0 128).data.toList = wordsBytes (fun _ => 0#256) 4 := by
  rw [← bytesNatBE_eq_natToBytesBE]
  rfl

/-- The words of a list of field elements, as bytes. -/
theorem wordsBytes_list : ∀ (l : List (Fr r)) (f : ℕ → U256),
    (∀ j < l.length, f j = wd (l.getD j 0)) →
    wordsBytes f l.length = l.flatMap fun v => wordBytes (wd v)
  | [], f, _ => by simp [wordsBytes]
  | a :: l, f, h => by
      rw [List.length_cons, Nat.add_comm, wordsBytes_add, List.flatMap_cons,
        wordsBytes_list l _ fun j hj => by
          rw [h (1 + j) (by simp; omega), Nat.add_comm, List.getD_cons_succ]]
      rw [wordsBytes_one, h 0 (by simp)]
      rfl

end Typed

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-- **The public data.**

    In words: start with the flags, a calldata whose public inputs and proof bytes are where the
    plan says, and the digest at `VK_DIGEST_MPTR`. The code ends normally at a cut (`AtWalk`) with
    `6 + n` words in the buffer, in the state of the typed walk after `headT`, with all messages
    unread. Only the buffer changes.

    That the number of public inputs is a field element (`n < r`) follows from `TrCtx.fits`.

    Used by `transcript_refines`. -/
theorem head_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) (digest : Fr r) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) G)) (V : Vars) (σ : Store) (hV : Flags V)
    (hd : σ (.mem "vk" 0) = wd digest) (hs : inst.size = tp.numInstances)
    (hi : ∀ j < tp.numInstances, wordFrom env.calldata (tp.instanceCptr + 32 * j) =
      wd (inst.getD j 0))
    (hp : tp.proofCptr + (encodeContractProof g1 ms).size = tp.numInstanceCptr)
    (hb : (env.calldata.drop tp.proofCptr).take (encodeContractProof g1 ms).size =
      (encodeContractProof g1 ms).data.toList) :
    ∃ s V' σ', (headT g1 digest inst).run ⟨Bytes.empty, ms⟩ = some ((), s) ∧
      semL C env ω (headCode tp) V σ = .next V' σ' ∧
      AtWalk g1 env tp s (6 + tp.numInstances) V' σ' ∧
      ∀ k, ¬ TrW (6 + tp.numInstances) k → σ' k = σ k := by
  obtain ⟨s, hr, h1, h2⟩ := absorb_forM inst.toList (⟨Bytes.empty ++ frToInputBE digest ++
    g1.toEip 1 ++ frToInputBE (inst.size : Fr r), ms⟩ : Sponge (Fr r) G)
  obtain ⟨b1, b2, b3, b4, b5⟩ := headStore_at env.calldata σ tp.numInstances tp.instanceCptr
    tp.numInstances
  have hn : tp.numInstances < r := by
    have := cx.fits
    have h : (2 : ℕ) ^ 256 ≤ 32 * r := by decide
    omega
  refine ⟨s, _, _, hr, head_sem C env ω V σ tp cx.helpers hV.1 hV.2 cx.fits
    (fun j hj => by rw [hi j hj]; exact wd_ult _), ⟨⟨⟨hV.1, hV.2⟩, rfl, ?_⟩, ?_, ?_, ?_⟩, b5⟩
  · rw [h2, show 6 + tp.numInstances = 1 + 4 + 1 + tp.numInstances by omega, wordsBytes_add,
      wordsBytes_add, wordsBytes_add, wordsBytes_one, b1, hd, wordsBytes_one, b3]
    have h0 : wordsBytes (fun j => headStore env.calldata σ tp.numInstances tp.instanceCptr
        tp.numInstances (.mem "tr" (1 + j))) 4 = (g1.toEip 1).data.toList := by
      rw [wordsBytes_congr (g := fun _ => 0#256) b2, cx.codec.toEip_one, zeros_128]
    have h5 := wordsBytes_list inst.toList (fun j => headStore env.calldata σ tp.numInstances
      tp.instanceCptr tp.numInstances (.mem "tr" (6 + j))) (fun j hj => by
        have hj : j < tp.numInstances := by simpa [hs] using hj
        rw [b4 j hj, hi j hj]
        simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?])
    rw [Array.length_toList, hs] at h5
    have h6 : wordBytes (BitVec.ofNat 256 tp.numInstances) =
        (frToInputBE (tp.numInstances : Fr r)).data.toList := by
      rw [frToInputBE, ZMod.val_natCast_of_lt hn]
      exact wordBytes_ofNat (Nat.lt_trans hn (by decide))
    rw [h0, h5, h6, append_toList, append_toList, append_toList, wordBytes_wd, hs,
      show (Bytes.empty : Bytes).data.toList = [] from rfl, List.nil_append]
  · rw [h1]; dsimp only; omega
  · rw [h1, ← hp, Nat.add_sub_cancel]; rfl
  · rw [h1, ← hp, Nat.add_sub_cancel]; exact hb

end Midfall.Proofs.Algebra.Stages
