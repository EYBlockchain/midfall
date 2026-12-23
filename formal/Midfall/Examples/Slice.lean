import Midfall.Ir.Blocks.Final
import Midfall.Proofs.Coverage.Blocks.Transcript
import Midfall.Proofs.Coverage.Blocks.Opening
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Algebra.Meaning.Transcript
import Midfall.Proofs.Algebra.Meaning.Opening

/-!
# Midfall.Examples.Slice: four printed blocks of the verifier, composed, ending in `return`

## Purpose
The vertical slice (SPEC §18.8): four blocks whose builders are printed byte-equal with the
deployed contract (`test/text`), composed with two lines of glue and the return block, proved
end to end: accepted by the check, meaning in closed form, and the lowering statement for the
printed Yul, in both directions (return iff the meaning returns, reject iff the meaning rejects).
The composition proves nothing again about the blocks: each block's triple, meaning, `noFlag`
fact and site fact come from its family's files (PLAN §3, decision 44). Layer: examples (SPEC §3).

The slice, at indentation 0:

```yul
// advice loop of phase 1 (n commitments)            -- Midfall.Ir.advLoopPC
buf_len := squeeze_to(buf_len, X4_MPTR)              -- Midfall.Ir.sqCallPC
let x4 := mload(X4_MPTR)                             -- Midfall.Ir.x4GluePC
let Q_EVAL_CPTR := proof_cptr                        -- qGluePC (here)
// x4 powers and v, nSets sets, both variants        -- Midfall.Ir.x4BlockPC
let y := scalar_inv(v)                               -- Midfall.Ir.siCallPC
mstore(RETURN_MPTR, 1)                               -- Midfall.Ir.finalPC
return(RETURN_MPTR, 0x20)
```

## Main definitions
* `hlpF tm`, `slC L tm`: the printed helpers as a table, and the slice's context.
* `qGluePC`: `let Q_EVAL_CPTR := proof_cptr` (glue: not text-tested, no deployed counterpart at
  that place).
* `slPC`, `slP`: the slice as builders, and its erasure.
* `S0`, `SlLay`: the start state and the one layout's hypotheses.
* `slMean`: the meaning in closed form.

## Main statements
* `slP_triple`: **the slice is accepted from its start state**, for every `n`, `nSets ≥ 1` and
  both variants.
* `slP_sites`: the site pass accepts it (one precompile call site).
* `slP_sem`: **the slice means `slMean`**, for any precompile function.
* `slMean_returned_iff`: when the meaning returns: exactly the word 1, exactly when every check
  passes.
* `slP_holds`, `slP_returns_iff`, `slP_rejects_iff`: the lowering statement for the printed Yul,
  and return and reject in both directions.

## Proof strategy
Triple: each block's triple carried to the slice's table (`Acc1.ext`), chained by `Acc.cons` and
`Acc.append` from the flag-free bottom of `S0`, each precondition discharged from the previous
post by the state simp set `st_simp` (with the family posts named) or `slots`; `Acc.clean` lifts
the flag-free prefix to the clean `S0`, and `return` closes it. Meaning: `semL_cons_next` and
`semL_append_next` down the program with each block's meaning. Lowering: `holds_block_any`, then
`block_returns_iff` and `block_rejects_iff`.

## Assumptions
`SlLay` (layout facts), `0 < nSets`, the invariant `Inv` between the start state and the EVM
state.

## References
SPEC §18.7, §18.8; PLAN §3 decisions 44 and 46. Deployed contract lines 992–1004, 1210, 3181,
3193, 3197–3213, 3489–3492. Moved from the slice prototype (round 2).
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering Midfall.Proofs.Coverage
open Midfall.Proofs.Algebra

/-! ### The helper table and the glue -/

/-- The helper table of the slice: the printed helpers, each entry `PFn.sig` of its builder. -/
def hlpF (tm : Nat) : Fns :=
  [scalarInvPF 0x2600 0, transcriptInitPF 0x80, commonWordPF 0, g1PF 0,
    squeezePF tm 0 .ch 0].map PFn.sig

/-- The slice's context. -/
def slC (L : Layout) (tm : Nat) : Ctx := ⟨L, hlpF tm⟩

/-- `common_uncompressed_g1`'s one-entry table is in the slice's table. -/
theorem fsub_g1 (tm : Nat) : FSub [g1Sig] (hlpF tm) := FSub.single rfl

/-- `squeeze_to`'s one-entry table is in the slice's table. -/
theorem fsub_sq (tm : Nat) : FSub [sqSig tm] (hlpF tm) := FSub.single rfl

/-- `scalar_inv`'s one-entry table is in the slice's table. -/
theorem fsub_si (tm : Nat) : FSub [siSig] (hlpF tm) := FSub.single rfl

/-- `let Q_EVAL_CPTR := proof_cptr`: the glue that names the evaluations' calldata pointer. -/
def qGluePC : PCode := .letE "Q_EVAL_CPTR" (pv "proof_cptr")

/-! ### The composition -/

/-- **The slice as builders**: the advice loop of phase 1, the `x4` squeeze of the
    `w = t0 + 4n` transcript words into `ch[ic]`, the glue, the `x4` block (`nSets` sets,
    `trunc` variant), `let y := scalar_inv(v)` (precompile site 0), then the return block. -/
def slPC (n t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool) : List PCode :=
  [advLoopPC 1 n t0 a0, sqCallPC (pn "X4_MPTR" chA) tm (t0 + 4 * n) ic, x4GluePC chA ic, qGluePC] ++
    x4BlockPC nSets trunc fA ++ siCallPC "y" "v" 0 :: finalPC rA

/-- **The proved code**: the erasure of `slPC`. -/
abbrev slP (n t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool) : List ACode :=
  toACodeL (slPC n t0 a0 tm ic chA nSets fA rA trunc)

/-- The erasure, segment by segment. -/
theorem slP_eq (n t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool) :
    slP n t0 a0 tm ic chA nSets fA rA trunc =
      (advLoopPC 1 n t0 a0).toACode :: (sqCallPC (pn "X4_MPTR" chA) tm (t0 + 4 * n) ic).toACode ::
        (x4GluePC chA ic).toACode :: qGluePC.toACode ::
        (toACodeL (x4BlockPC nSets trunc fA) ++
          [(siCallPC "y" "v" 0).toACode, .store (al rA) .out 0 (al 1), .ret (al rA) .out 0]) := by
  simp [slP, slPC, toACodeL_append, toACodeL, finalPC_toACode]

/-- The names in scope at the start. -/
def N0 : List String := ["advice_walk", "proof_cptr", "buf_len", "r"]

/-- **The start state**: four names in scope, the three cursors and `r` known, the meaningful
    slots `D0`, clean (no failure untested), no flags. -/
def S0 (L : Layout) (p0 t0 a0 : Nat) (D0 : DSet) : SState :=
  { ns := N0,
    K := [("buf_len", BitVec.ofNat 256 (L.addr .tr t0)), ("proof_cptr", BitVec.ofNat 256 p0),
      ("advice_walk", BitVec.ofNat 256 (L.addr .adv a0)), ("r", rW)], D := D0, clean := true,
    flags := [] }

/-- **The one layout's hypotheses**: the blocks' layout facts, nothing else. -/
structure SlLay (L : Layout) (n p0 t0 a0 tm ic chA fA rA : Nat) (D0 : DSet) : Prop where
  /-- `tr` starts at `TRANSCRIPT_MPTR`. -/
  trB : (L.region .tr).base = tm
  /-- The absorbed words lie in `tr`. -/
  trW : t0 + 4 * n ≤ (L.region .tr).words
  /-- `tr` has a word 0. -/
  tr0 : 0 < (L.region .tr).words
  /-- The advice words lie in `adv`. -/
  advW : a0 + 4 * n ≤ (L.region .adv).words
  /-- `tr` lies below `adv`. -/
  o1 : tm + 32 * (L.region .tr).words ≤ (L.region .adv).base
  /-- `adv` lies below `ch`. -/
  o2 : (L.region .adv).base + 32 * (L.region .adv).words ≤ (L.region .ch).base
  /-- `ch` lies below `fEval` (so the writes of the first two blocks keep `fEval[0]`). -/
  o3 : (L.region .ch).base + 32 * (L.region .ch).words ≤ (L.region .fEval).base
  /-- The challenge slot lies in `ch`. -/
  chW : ic < (L.region .ch).words
  /-- `fEval` has a word 0. -/
  fW : 0 < (L.region .fEval).words
  /-- `fr` is at the printed `0x2600`. -/
  frB : (L.region .fr).base = 0x2600
  /-- `fr` has 6 words. -/
  frW : 6 ≤ (L.region .fr).words
  /-- `out` has a word 0. -/
  outW : 0 < (L.region .out).words
  /-- The proof cursor does not wrap. -/
  cp : p0 + 128 * n < 2 ^ 256
  /-- `X4_MPTR` is the challenge slot's address. -/
  chA : chA = L.addr .ch ic
  /-- `F_EVAL_MPTR` is `fEval[0]`'s address. -/
  fA : fA = L.addr .fEval 0
  /-- `RETURN_MPTR` is `out[0]`'s address. -/
  rA : rA = L.addr .out 0
  /-- The transcript words before the advice are meaningful at the start. -/
  dTr : ∀ j < t0, D0.has L .tr j = true
  /-- `fEval[0]` is meaningful at the start. -/
  dF : D0.has L .fEval 0 = true
  /-- The read-only region, if any, and its address variable are called `vk`. -/
  rom : L.RomNamed .vk "vk"

/-- **The slice is accepted from its start state**, for every `n`, `nSets ≥ 1` and both
    variants; it ends in `return`, so any bound `T` follows it.

    Hypotheses: `hn`, `H`.

    What it does not say: anything about the meaning (`slP_sem`).

    Used by `slP_holds`. -/
theorem slP_triple (L : Layout) (n p0 t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool)
    (D0 : DSet) (fs : Option (List String)) (T : SState) (hn : 0 < nSets)
    (H : SlLay L n p0 t0 a0 tm ic chA fA rA D0) :
    Acc (slC L tm) fs (S0 L p0 t0 a0 D0) (slP n t0 a0 tm ic chA nSets fA rA trunc) T := by
  -- Strategy: the flag-free prefix from the bottom of `S0` with each block's triple, every post
  -- a function of the previous one; `Acc.clean` lifts it to the clean `S0`; then `return`.
  -- (1) the prefix, with each precondition by `st_simp`/`slots`; (2) the prefix is flag-free;
  -- (3) the clean lift and `return`.
  have := H.trB; have := H.trW; have := H.tr0; have := H.advW; have := H.o1; have := H.chW
  have := H.fW; have := H.dTr; have := H.dF; have := H.outW; have := H.o2; have := H.o3
  -- (1)
  have hpre : Acc (slC L tm) fs (botF (S0 L p0 t0 a0 D0))
      ((advLoopPC 1 n t0 a0).toACode :: (sqCallPC (pn "X4_MPTR" chA) tm (t0 + 4 * n) ic).toACode ::
        (x4GluePC chA ic).toACode :: qGluePC.toACode ::
        (toACodeL (x4BlockPC nSets trunc fA) ++
          [(siCallPC "y" "v" 0).toACode, .store (al rA) .out 0 (al 1)]))
      (stPost L .out 0 (siPost L "y" "v" (x4U trunc (letLow "Q_EVAL_CPTR" (av "proof_cptr")
        (letLow "x4" (.load (al chA) .ch ic) (sqPost L tm ic (advEnd L (botF (S0 L p0 t0 a0 D0))
        n p0 t0 a0)))) nSets))) := by
    refine Acc.cons (Acc1.ext (C := g1C L) (fsub_g1 tm) (adv_loop L _ n p0 t0 a0 fs
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, H.trW, H.advW, H.cp, ?_, H.rom⟩)) <|
      Acc.cons (Acc1.ext (C := sqC L tm) (fsub_sq tm) (sq_triple L "X4_MPTR" tm (t0 + 4 * n) ic
        chA fs _ ⟨?_, ?_, H.trB, H.trW, H.tr0, ?_, H.chW, H.chA, H.rom⟩)) <|
      Acc.cons (Acc1.letE_post ?_ ?_ (H.rom.varFree (by decide))) <|
      Acc.cons (Acc1.letE_post ?_ ?_ (H.rom.varFree (by decide))) <|
      Acc.append (x4_triple L (hlpF tm) nSets fA trunc fs _
        ⟨?_, ?_, ?_, ?_, ?_, ?_, hn, H.fA, H.fW, ?_, H.rom⟩) <|
      Acc.cons (Acc1.ext (C := siC L) (fsub_si tm) (si_triple L "y" "v" 0 fs _
        ⟨by decide, ?_, ?_, H.frB, H.frW, H.rom⟩)) <|
      Acc.cons (Acc1.store_lit H.rA (by simp [slC, slotOk, H.outW])
        (H.rom.isRom (by decide))) (Acc.nil (SLe.refl _ _))
    all_goals simp [st_simp, slC, advE, advEnd, advD, sqPost, x4U, S0, N0]
    · omega
    · intro j hj; slots [botF]
    · exact ⟨⟨by rw [H.chA, Layout.addr], H.chW⟩, by slots [botF]⟩
    · exact fun k => ⟨idxName_ne rfl k, idxName_ne rfl k, idxName_ne rfl k, idxName_ne rfl k,
        idxName_ne rfl k, idxName_ne rfl k⟩
    · slots [botF]
    · refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨j, -, -, h⟩ := mem_pN.mp h; exact idxName_ne rfl j h.symm
      · cases trunc
        · exact fun h => idxName_ne rfl 0 h.symm
        · decide
  -- (2)
  have hnf : noFlagL ((advLoopPC 1 n t0 a0).toACode ::
      (sqCallPC (pn "X4_MPTR" chA) tm (t0 + 4 * n) ic).toACode :: (x4GluePC chA ic).toACode ::
      qGluePC.toACode :: (toACodeL (x4BlockPC nSets trunc fA) ++
        [(siCallPC "y" "v" 0).toACode, .store (al rA) .out 0 (al 1)])) = true := by
    have h1 := adv_noFlag n t0 a0
    rw [← advLoopPC_toACode 1] at h1
    simp only [noFlagL, noFlagL_append, h1, sq_noFlag, x4_noFlag, si_noFlag]; rfl
  -- (3)
  have hpre' := Acc.clean hpre hnf
  rw [slP_eq, show ∀ (a b c d e f g : ACode) (X : List ACode), a :: b :: c :: d :: (X ++ [e, f, g])
    = (a :: b :: c :: d :: (X ++ [e, f])) ++ [g] by simp]
  rw [show clS (botF (S0 L p0 t0 a0 D0)) = S0 L p0 t0 a0 D0 from rfl] at hpre'
  refine Acc.append hpre' (Acc.cons (T1 := T) ?_ (Acc.nil (SLe.refl _ _)))
  refine Acc1.ret_lit rfl H.rA (by simp [slC, slotOk, H.outW]) ?_
  exact (DSet.has_write_iff ..).mpr (Or.inl ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩)

/-- **The call sites are numbered**: the site pass accepts the slice from 0, and the only site
    is `scalar_inv`'s precompile call (site 0). Used by `slP_holds`. -/
theorem slP_sites (n t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool) :
    sitesL (slP n t0 a0 tm ic chA nSets fA rA trunc) 0 = some 1 := by
  -- Strategy: each block's site fact, joined by `sitesL_append`.
  have hl := adv_sites n t0 a0 0
  rw [← advLoopPC_toACode 1] at hl
  rw [slP_eq]
  simp [sitesL, hl, sq_sites, sitesL_append, x4_sites, si_sites, ACode.sites, x4GluePC, qGluePC,
    PCode.toACode]

/-! ### The meaning -/

/-- **The meaning of the slice, in closed form.** Every advice point passes its checks, else
    reject. Then `σ₁` is the store with the points copied, `x = H(tr[0 … w-1]) mod r` the
    challenge (`w = t0 + 4n`), `σ₂` the store with the hash at `tr[0]` and `x` at `ch[ic]`, `v`
    the `x4` block's sum (`vFin`, at the proof cursor after the points). Zero `v` rejects;
    otherwise the modexp precompile runs, and a failed or short answer rejects; else the slice
    returns the word 1. -/
def slMean (env : ExecEnv) (P : Precompiles) (σ : Store) (n p0 t0 a0 ic nSets : Nat)
    (trunc : Bool) : Res :=
  if ∀ j < n, g1Ok env.calldata (p0 + 128 * j) then
    let σ1 := advStore env.calldata σ p0 t0 a0 n
    let σ2 := sqStore env σ1 (t0 + 4 * n) ic
    let x := sqHash env σ1 (t0 + 4 * n) % rW
    let v := vFin trunc env.calldata (BitVec.ofNat 256 (p0 + 128 * n)) x (σ2 (.mem .fEval 0))
      nSets
    if v = 0 then .reject else
    match P (BitVec.ofNat 256 5) (siIn v) with
    | none => .reject
    | some out => if siIO.lenOk out then
        .returned 1 ((Store.setOut (frameStore σ2 v) siIO out).set (.mem .out 0) 1)
      else .reject
  else .reject

/-- **The slice means `slMean`**, in the ordinary world, for any precompile function `P`.

    Hypotheses: the four variables read at the start, no wrap of the proof cursor, `nSets ≥ 1`.

    Used by `slP_holds`. -/
theorem slP_sem (L : Layout) (env : ExecEnv) (P : Precompiles) (V : Vars) (σ : Store)
    (b aw : U256) (n p0 t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool) (hn : 0 < nSets)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p0))
    (ha : look V "advice_walk" = some aw) (hr : look V "r" = some rW)
    (hc : p0 + 128 * n < 2 ^ 256) :
    semL (slC L tm) env (Oracle.ordinary P) (slP n t0 a0 tm ic chA nSets fA rA trunc) V σ =
      slMean env P σ n p0 t0 a0 ic nSets trunc := by
  -- Strategy: `semL_cons_next`/`semL_append_next` down the program with each block's meaning
  -- (`advLoopP_sem`, `sq_sem`, `x4_sem`, `si_sem`); the glue, the store and `return` by `simp`.
  -- (1) the advice loop, and its rejection; (2) the squeeze and the glue; (3) the `x4` block;
  -- (4) `scalar_inv` and the return block.
  -- (1)
  have hA := advLoopP_sem (slC L tm) env (Oracle.ordinary P) V σ b aw n p0 t0 a0 rfl hb hp ha hc
  rw [← advLoopPC_toACode 1] at hA
  rw [slP_eq]
  by_cases hg : ∀ j < n, g1Ok env.calldata (p0 + 128 * j)
  rotate_left
  · rw [ite_eq_right hg] at hA
    simp only [slMean, ite_eq_right hg, semL, hA]
  rw [ite_eq_left hg] at hA
  simp only [slMean, ite_eq_left hg]
  generalize advStore env.calldata σ p0 t0 a0 n = σ1 at hA ⊢
  -- (2)
  have hS := sq_sem (slC L tm) env (Oracle.ordinary P) (advF V b aw p0 n) σ1 "X4_MPTR" tm
    (t0 + 4 * n) ic chA rfl
  generalize hV2 : vset (advF V b aw p0 n) "buf_len" (BitVec.ofNat 256 tm + 32#256) = V2 at hS
  have hV2r : look V2 "r" = some rW := by subst hV2; simp [advF, look_vset_ne, hr]
  have hV2p : look V2 "proof_cptr" = some (BitVec.ofNat 256 (p0 + 128 * n)) := by
    subst hV2
    rw [look_vset_ne _ _ _ _ (by decide), advF, look_vset_same _ _ _ (by
      simp only [vset_names]; exact mem_of_look hp)]
  have h4 : semL (slC L tm) env (Oracle.ordinary P) [(advLoopPC 1 n t0 a0).toACode,
      (sqCallPC (pn "X4_MPTR" chA) tm (t0 + 4 * n) ic).toACode, (x4GluePC chA ic).toACode,
      qGluePC.toACode] V σ =
      .next (("Q_EVAL_CPTR", BitVec.ofNat 256 (p0 + 128 * n)) ::
        ("x4", sqHash env σ1 (t0 + 4 * n) % rW) :: V2) (sqStore env σ1 (t0 + 4 * n) ic) := by
    rw [semL_cons_next _ hA, semL_cons_next _ hS]
    simp [semL, ACode.sem, AExpr.eval, x4GluePC, qGluePC, PCode.toACode, PExpr.toAExpr, sqStore,
      look_cons, hV2p, Store.set]
  generalize sqHash env σ1 (t0 + 4 * n) % rW = x at h4 ⊢
  generalize sqStore env σ1 (t0 + 4 * n) ic = σ2 at h4 ⊢
  generalize BitVec.ofNat 256 (p0 + 128 * n) = q at h4 ⊢
  -- (3)
  have h5 := x4_sem (slC L tm) env (Oracle.ordinary P) (("Q_EVAL_CPTR", q) :: ("x4", x) :: V2) σ2
    nSets fA trunc x q hn (by simp [look_cons]) (by simp [look_cons, hV2r]) (by simp [look_cons])
  rw [show ∀ (a b c d : ACode) (Y : List ACode), a :: b :: c :: d :: Y = [a, b, c, d] ++ Y from
    fun _ _ _ _ _ => rfl, semL_append_next _ h4, semL_append_next _ h5]
  -- (4)
  simp only [semL]
  rw [si_sem _ _ _ _ _ _ _ _ _ rfl (by rw [List.cons_append, look_cons, ite_eq_left rfl])]
  generalize vFin trunc env.calldata q x (σ2 (.mem .fEval 0)) nSets = v
  by_cases h0 : v = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  cases P (BitVec.ofNat 256 5) (siIn v) with
  | none => rfl
  | some out =>
      by_cases hl : siIO.lenOk out = true
      · simp [hl, ACode.sem, AExpr.eval, Store.set]
      · simp [hl]

/-- **When the slice returns**: exactly the word 1, exactly when every check passes (every advice
    point, a nonzero `v`, and a full answer from the modexp precompile). -/
theorem slMean_returned_iff (env : ExecEnv) (P : Precompiles) (σ : Store)
    (n p0 t0 a0 ic nSets : Nat) (trunc : Bool) (w : U256) :
    (∃ σ', slMean env P σ n p0 t0 a0 ic nSets trunc = .returned w σ') ↔
      w = 1 ∧ (∀ j < n, g1Ok env.calldata (p0 + 128 * j)) ∧
      let σ1 := advStore env.calldata σ p0 t0 a0 n
      let v := vFin trunc env.calldata (BitVec.ofNat 256 (p0 + 128 * n))
        (sqHash env σ1 (t0 + 4 * n) % rW) (sqStore env σ1 (t0 + 4 * n) ic (.mem .fEval 0)) nSets
      v ≠ 0 ∧ ∃ out, P (BitVec.ofNat 256 5) (siIn v) = some out ∧ siIO.lenOk out = true := by
  -- Strategy: unfold `slMean` and split on each test.
  unfold slMean
  dsimp only
  generalize vFin trunc env.calldata (BitVec.ofNat 256 (p0 + 128 * n))
    (sqHash env (advStore env.calldata σ p0 t0 a0 n) (t0 + 4 * n) % rW)
    (sqStore env (advStore env.calldata σ p0 t0 a0 n) (t0 + 4 * n) ic (.mem .fEval 0)) nSets = v
  by_cases hg : ∀ j < n, g1Ok env.calldata (p0 + 128 * j)
  · rw [ite_eq_left hg]
    by_cases h0 : v = 0
    · rw [ite_eq_left h0]; simp [h0]
    · rw [ite_eq_right h0]
      cases hP : P (BitVec.ofNat 256 5) (siIn v) with
      | none => simp
      | some out =>
          by_cases hl : siIO.lenOk out = true
          · simp only [ite_eq_left hl]; simp [hl]
            exact ⟨fun h => ⟨h.symm, hg, h0⟩, fun h => h.1.symm⟩
          · simp [hl]
  · rw [ite_eq_right hg]; simp [hg]

/-! ### The lowering, both directions -/

section Lower
variable (P : Precompiles) (L : Layout) (n p0 t0 a0 tm ic chA nSets fA rA : Nat) (trunc : Bool)
  (D0 : DSet) (env : ExecEnv) (funs : FunEnv (DG (ordinaryCalls P) ExternalGas.any)) (V : Vars)
  (σ : Store) (st : EvmState)

/-- The printed Yul of the slice: the helper definitions, then the erased code. -/
abbrev slYul : List (Stmt EVM.Op) :=
  emitFns (slC L tm).F ++ emitL (slP n t0 a0 tm ic chA nSets fA rA trunc)

/-- **The composed lowering statement** (`holds_block` at `World.ordinaryAny P`): from an EVM
    state related to the start state by the invariant, every run of the printed block ends as
    `Post` of `slMean` says, memory outside the layout kept, and some run exists. The variables
    the slice reads come from the invariant (`Inv.look`). -/
theorem slP_holds (hn : 0 < nSets) (H : SlLay L n p0 t0 a0 tm ic chA fA rA D0)
    (hI : Inv L env (S0 L p0 t0 a0 D0) σ V st) :
    ∃ R, BlockTT P funs V st (slYul L n t0 a0 tm ic chA nSets fA rA trunc) L env
      (S0 L p0 t0 a0 D0).ns.length (slMean env P σ n p0 t0 a0 ic nSets trunc) R := by
  -- Strategy: the check result from `slP_triple` at the start state; `holds_block_any`; the
  -- meaning rewritten by `slP_sem`, its lookups read off the start state by `Inv.look`.
  obtain ⟨R, hR, -, -⟩ := slP_triple L n p0 t0 a0 tm ic chA nSets fA rA trunc D0 none
    (S0 L p0 t0 a0 D0) hn H _ (SLe.refl _ _)
  refine ⟨R, ?_⟩
  have h := holds_block_any P (slC L tm)
    (slP n t0 a0 tm ic chA nSets fA rA trunc) _ (isBlockOf_append _ _) (S0 L p0 t0 a0 D0) R hR 1
    (slP_sites ..) env funs V σ st hI
  rwa [slP_sem L env P V σ (BitVec.ofNat 256 (L.addr .tr t0))
      (BitVec.ofNat 256 (L.addr .adv a0)) n p0 t0 a0 tm ic chA nSets fA rA trunc hn
    (Inv.look hI (by simp [S0, look_cons])) (Inv.look hI (by simp [S0, look_cons]))
    (Inv.look hI (by simp [S0, look_cons])) (Inv.look hI (by simp [S0, look_cons])) H.cp] at h

/-- **Return, both directions, for the slice**: the printed Yul halts returning the bytes of
    `w` iff the meaning returns `w` (by `slMean_returned_iff`: iff `w = 1` and every check
    passes), and then every run does. -/
theorem slP_returns_iff (hn : 0 < nSets) (H : SlLay L n p0 t0 a0 tm ic chA fA rA D0)
    (hI : Inv L env (S0 L p0 t0 a0 D0) σ V st) (w : U256) :
    ((∃ σ', slMean env P σ n p0 t0 a0 ic nSets trunc = .returned w σ') ↔
      ∃ V' st' o, Step (DG (ordinaryCalls P) ExternalGas.any) funs V st
        (.stmt (.block (slYul L n t0 a0 tm ic chA nSets fA rA trunc))) (.sres V' st' o) ∧
        st'.halted = some (.ret, Bytes.wordBytes w)) ∧
    ((∃ σ', slMean env P σ n p0 t0 a0 ic nSets trunc = .returned w σ') → ∀ V' st' o,
      Step (DG (ordinaryCalls P) ExternalGas.any) funs V st
        (.stmt (.block (slYul L n t0 a0 tm ic chA nSets fA rA trunc))) (.sres V' st' o) →
      st'.halted = some (.ret, Bytes.wordBytes w)) :=
  let ⟨_, T⟩ := slP_holds P L n p0 t0 a0 tm ic chA nSets fA rA trunc D0 env funs V σ st hn H hI
  block_returns_iff T w

/-- **Reject, both directions, for the slice**: the meaning rejects iff some run of the printed
    Yul reverts with empty data, and then every run does. -/
theorem slP_rejects_iff (hn : 0 < nSets) (H : SlLay L n p0 t0 a0 tm ic chA fA rA D0)
    (hI : Inv L env (S0 L p0 t0 a0 D0) σ V st) :
    (slMean env P σ n p0 t0 a0 ic nSets trunc = .reject ↔
      ∃ V' st', Step (DG (ordinaryCalls P) ExternalGas.any) funs V st
        (.stmt (.block (slYul L n t0 a0 tm ic chA nSets fA rA trunc))) (.sres V' st' .halt) ∧
        Rejected st') ∧
    (slMean env P σ n p0 t0 a0 ic nSets trunc = .reject → ∀ V' st' o,
      Step (DG (ordinaryCalls P) ExternalGas.any) funs V st
        (.stmt (.block (slYul L n t0 a0 tm ic chA nSets fA rA trunc))) (.sres V' st' o) →
      o = .halt ∧ Rejected st') :=
  let ⟨_, T⟩ := slP_holds P L n p0 t0 a0 tm ic chA nSets fA rA trunc D0 env funs V σ st hn H hI
  block_rejects_iff T
end Lower

end Midfall.Examples
