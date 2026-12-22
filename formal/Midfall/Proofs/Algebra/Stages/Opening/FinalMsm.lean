import Midfall.Proofs.Algebra.Stages.Opening.CallsWords
import Midfall.Proofs.Algebra.Stages.Opening.MsmValue
import Midfall.Proofs.Algebra.Stages.Opening.MsmWrite

/-!
# Midfall.Proofs.Algebra.Stages.Opening.FinalMsm: the last multiplication and `v`

## Purpose
Sub-block 5 of the opening section: the final commitment, by one call of the precompile `G1MSM`, and
the value `v`. Layer: algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `readV`, `powV`: the variables after the four reads, and after the block of the powers.

## Main statements
* `powV_vars`: they are what the pairs read.
* `finalHead_sem`: the first half: the reads, the powers of `x4`, and `v`.
* `finalMsm_refines`: **the block leaves the final commitment and `v`.**

## Proof strategy
In the order of the code: `x4_sem_at` and `vFin_wd` for the first half; `msmPairs_sem` for the
frame; `msm_answer` with `msmPairsT_sum` for the answer of the precompile; `flagCall_point` for the
call; one store.

## Assumptions
Honest precompiles (`HonestPrecompiles`), whose model computes in the group (`Eip2537.Holds`), and
the laws of the encoding of points (`G1CodecLaws`). `hfit` as in FEval.lean.

## Not covered
A calldata with a point outside the group. It is not the encoding of typed values: `garbage`
(`Stages/Garbage/Accepted.lean`).

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1529-1688`; deployed contract lines 3187–3380;
EIP-2537.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan)

/-! ### The variables -/

/-- The variables after the four reads. -/
def readV (p : Plan) {G : Type} (a : OpenArg G) (V : Vars) : Vars :=
  ("Q_EVAL_CPTR", BitVec.ofNat 256 p.layout.qEvalsCptr) :: ("lin_one_minus_x_n", wd a.2.2.2) ::
    ("lin_x_split", wd a.2.2.1) :: ("x4", wd a.1.x4) :: V

/-- The variables after the block of the powers of `x4` and of `v`. -/
def powV (p : Plan) {G : Type} (a : OpenArg G) (v : Fr r) (V : Vars) : Vars :=
  ("v", wd v) :: pV (cutT p) (wd a.1.x4) p.sets.length ++
    hdV (cutT p) (wd a.1.x4) p.sets.length :: readV p a V

/-- A name that is neither `v` nor a power reads through that block's variables. -/
theorem look_powV (p : Plan) {G : Type} (a : OpenArg G) (v : Fr r) (V : Vars) {y : String}
    (h₁ : "v" ≠ y) (h₂ : idxFree "x4_pow_" y = true) (h₃ : "x4_pow_full" ≠ y) :
    look (powV p a v V) y = look (readV p a V) y := by
  rw [powV, List.cons_append, look_cons, ite_eq_right h₁,
    look_pV_ne _ _ (fun j => idxName_ne h₂ j), look_hdV _ _ _ _ (fun j => idxName_ne h₂ j) h₃]

/-- **These variables are what the pairs read.** -/
theorem powV_vars (p : Plan) {G : Type} (a : OpenArg G) (v : Fr r) (V : Vars)
    (hr : look V "r" = some rW) : MsmVars p a (powV p a v V) where
  mod := by
    rw [look_powV p a v V (by decide) (by decide) (by decide)]; simpa [readV, look_cons] using hr
  x4 s h1 h2 := by
    rw [Holds, powV, List.cons_append, look_cons,
      ite_eq_right (Ne.symm (idxName_ne (by decide) s)), look_pV _ _ (by omega) _ h2, powE_wd]
  split := by
    rw [Holds, look_powV p a v V (by decide) (by decide) (by decide)]; simp [readV, look_cons]
  oneMinus := by
    rw [Holds, look_powV p a v V (by decide) (by decide) (by decide)]; simp [readV, look_cons]

/-! ### The sub-block -/

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The first half**: the reads, the powers of `x4`, and `v`, which is the typed `vT`. -/
theorem finalHead_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : Plan) (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G₁) (hfit : p.layout.numInstanceCptr < 2 ^ 256)
    (a : OpenArg G₁) (fe : Fr r) (V : Vars) (σ : Store) (hr : look V "r" = some rW)
    (h : RepMsmIn g1 env p vk (a, fe) σ) (t : List Trivia) :
    semL C env ω (toACodeL ([.pre t (x4GluePC (p.opening.at' .x4) (p.opening.ix .x4) "data"),
        .letE "lin_x_split" (p.opening.ld .quotient),
        .letE "lin_one_minus_x_n" (p.opening.winLd .quotient 1),
        .letE "Q_EVAL_CPTR" (p.opening.ld .qEvalCptr)] ++
      x4BlockPC p.opening.sets.length p.opening.truncated (p.opening.at' .fEval) "data"
        (p.opening.ix .fEval))) V σ = .next (powV p a (vT p a.1 fe) V) σ := by
  have hn : p.opening.sets.length = p.sets.length := by rw [sched_sets, List.length_map]
  have e₁ : semL C env ω (toACodeL [.pre t (x4GluePC (p.opening.at' .x4) (p.opening.ix .x4) "data"),
      .letE "lin_x_split" (p.opening.ld .quotient),
      .letE "lin_one_minus_x_n" (p.opening.winLd .quotient 1),
      .letE "Q_EVAL_CPTR" (p.opening.ld .qEvalCptr)]) V σ = .next (readV p a V) σ := by
    simp only [toACodeL, PCode.toACode, x4GluePC, PExpr.toAExpr, OpeningSchedule.ld,
      OpeningSchedule.winLd, semL, ACode.sem, AExpr.eval, h.x4, h.split, h.oneMinus, h.qCptr]
    rfl
  have hc : p.opening.truncated = cutT p := rfl
  have hv := vFin_wd p a.1 env.calldata (BitVec.ofNat 256 p.layout.qEvalsCptr) fe (sets_pos hs)
    fun s hs => by rw [qEvals_fit hfit (Nat.le_of_lt hs)]; exact h.qEvals s hs
  have hf : σ (.mem "data" (p.opening.ix .fEval)) = wd fe := h.fEval
  rw [toACodeL_append, semL_append_next _ e₁, hn, hc,
    x4_sem_at C env ω _ σ _ _ _ (wd a.1.x4) (BitVec.ofNat 256 p.layout.qEvalsCptr) _ _ (sets_pos hs)
      (by simp [readV, look_cons]) (by simpa [readV, look_cons] using hr)
      (by simp [readV, look_cons]), hf, hv]
  rfl

/-- **The last multiplication.**

    Reading: from the entry, `f_eval` and the powers of `x1`, the block leaves the final commitment
    at `FINAL_COM_MPTR` and `v` at `V_MPTR`. It never rejects: every point is in the group and there
    is at least one pair, so the call succeeds. -/
theorem finalMsm_refines (C : Ctx) (env : ExecEnv) (p : Plan) (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G₁) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1)
    (hfit : p.layout.numInstanceCptr < 2 ^ 256) (site : ℕ) :
    RefinesIn (finalMsmW p) (RepMsmIn g1 env p vk) (RepFinal g1 p)
      (fun a : OpenArg G₁ × Fr r => some (finalComT p vk a.1.1 a.1.2.1 a.1.2.2, vT p a.1.1 a.2))
      (semL C env (Oracle.ordinary Pc) (finalMsmC p site)) := by
  refine refinesIn_own (f := fun a : OpenArg G₁ × Fr r =>
    (finalComT p vk a.1.1 a.1.2.1 a.1.2.2, vT p a.1.1 a.2)) fun ⟨a, fe⟩ V σ hV h => ?_
  -- the first half, the pairs
  have e₁ := finalHead_sem C env (Oracle.ordinary Pc) p hs vk hfit a fe V σ hV.2 h
    [c' "build final_com and v (KZG single-opening proof, fused MSM)",
      c' s!"final MSM input length from circuit/VK shape: {p.opening.msmTerms} term(s)"]
  have hW := powV_vars p a (vT p a.1 fe) V hV.2
  obtain ⟨A, σ₁, e₂, hA, hp, f₁⟩ := msmPairs_sem C env (Oracle.ordinary Pc) p hs vk a
    (powV p a (vT p a.1 fe) V) σ hW.mod hW.x4 hW.split hW.oneMinus h.x1 h.buckets h.coms
  -- the call
  obtain ⟨hsum, hlen⟩ := msmPairsT_sum p vk a
  have hne : msmPairsT p vk a ≠ [] := by rw [msmPairsT_eq]; simp
  have hans := msm_answer hP hH hc (msmPairsT p vk a) hne (fun j => σ₁ (.mem "msm" (0 + j)))
    fun i q hq => by simpa using hp i q hq
  rw [hlen, hsum] at hans
  have hsu : look (A ++ powV p a (vT p a.1 fe) V) "success" = some 1 := by
    rw [LinVars.look hA _ (by decide), look_powV p a _ V (by decide) (by decide) (by decide)]
    simpa [readV, look_cons] using hV.1
  obtain ⟨σ₂, e₃, h₃, f₂⟩ := flagCall_point hc C env (A ++ powV p a (vT p a.1 fe) V) σ₁ site
    { addr := 0x0c, inE := pm p.opening.msmFrame.addr, inR := p.opening.msmFrame.reg,
      inI := p.opening.msmFrame.ix, inW := 5 * p.opening.msmTerms, outE := p.opening.adr .finalCom,
      outR := "data", outI := p.opening.ix .finalCom, outW := 4, inF := .hexMin, outF := .hexMin }
    rfl _ hsu hans
  -- `v` is stored
  have hv : (pv "v").toAExpr.eval env (A ++ powV p a (vT p a.1 fe) V) σ₂ = wd (vT p a.1 fe) :=
    Ev.var ((LinVars.look hA _ (by decide)).trans (by simp [powV, look_cons]))
  have hix₁ := openIx_word p .v
  have hix₂ := openIx_word p .finalCom
  simp only [OpeningWord.entry] at hix₁ hix₂
  refine ⟨A ++ powV p a (vT p a.1 fe) [], σ₂.set (.mem "data" (p.opening.ix .v)) (wd (vT p a.1 fe)),
    ?_, ⟨fun j hj => ?_, by simp [Store.set]⟩, fun k hk => ?_⟩
  · have hA' : ∀ v, A ++ powV p a v V = A ++ powV p a v [] ++ V := fun v => by
      simp [powV, readV]
    unfold OpeningSchedule.finalMsmPC
    dsimp only
    rw [List.append_assoc (_ ++ x4BlockPC _ _ _ _ _), toACodeL_append,
      toACodeL_append (_ ++ x4BlockPC _ _ _ _ _), List.append_assoc, semL_append_next _ e₁,
      semL_append_next _ e₂, ← hA']
    refine (semL_append_next [_] e₃).trans ?_
    simp only [semL, PCode.toACode, ACode.sem, hv]
  · have : p.opening.ix .finalCom + j ≠ p.opening.ix .v := by omega
    simp only [Store.set, Slot.mem.injEq, true_and, this, ite_false]
    exact h₃ j hj
  · simp only [finalMsmW, not_or] at hk
    obtain ⟨n₁, n₂, n₃⟩ := hk
    have : k ≠ .mem "data" (p.opening.ix .v) := fun h => n₃ ⟨0, by omega, h⟩
    simp only [Store.set, this, ite_false]
    exact (f₂ k n₂).trans (f₁ k n₁)

end

end Midfall.Proofs.Algebra.Stages
