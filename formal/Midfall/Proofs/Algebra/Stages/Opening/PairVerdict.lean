import Midfall.Proofs.Algebra.Stages.Opening.PairCall
import Midfall.Proofs.Algebra.Stages.Opening.PairStore
import Midfall.Proofs.Algebra.Stages.Scope

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairVerdict: the pairing check and the return (WV)

## Purpose
The contract ends with a test of `success`, one call of the helper `ec_pairing` on the two points of
the pairing, and the return of the word 1. This file proves that this code returns 1 when the typed
check `checkT` holds, and reverts when it does not. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `RepG2`: the two points of `G₂` in the key.
* `ecVars`, `ecIO`, `ecFill`: the variables of the helper's body, the static data of its call, and
  the store after its four copies.

## Main statements
* `checkT_iff_contract`: the typed check is the equation that the contract asks for.
* `setOut_word`: the output slot of a one-word call holds the answer.
* `ecFill_answer`: what the precompile answers on the helper's frame.
* `ecPairing_sem`: the meaning of the helper's body.
* `verdict_refines`: **the end of the contract returns 1 when `checkT` holds, and reverts when it
  does not.**

## Proof strategy
The body of the helper copies the four points into the scratch region `pair`, calls the precompile
and tests its answer; `pairing_answer` says what the answer is. The four copies read `data` and `vk`
and write `pair`, so the order does not matter. The rest is the evaluation of the call and of the
return.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds` and `G1CodecLaws`; the two encodings in `G₂` have 256 bytes;
the helper table has the printed `ec_pairing`. All as hypotheses.

## Not covered
Calls of `ec_pairing` with `success = 0`: the statement before the call excludes them.

## References
`Midfall/Ir/Blocks/Pairing.lean` (`ecPairingPF`), `Midfall/Ir/Blocks/Final.lean`;
`templates/partials/verifier/FinalPairing.yul:59-80`, `TraceReturn.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars semL look toACodeL PCode lowIx vset
  look_cons pv pd)
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Gen (Plan)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-! ### The key's points and the equation -/

/-- **The two points of `G₂` in the key**: `RepKey.g2` and `RepKey.negSG2` (`EarlyRel.lean`), the
    part of the key that the verdict reads. -/
structure RepG2 (c₂ : G2Enc G₂) (params : ParamsVerifierKZG G₁ G₂) (σ : Store) : Prop where
  /-- `G2_BASE_MPTR`. -/
  g2 : ∀ j < 8, σ (.mem "vk" (16 + j)) =
    wordFrom (c₂.toEip params.nG2Prepared⁻¹).data.toList (32 * j)
  /-- `NEG_S_G2_BASE_MPTR`. -/
  negSG2 : ∀ j < 8, σ (.mem "vk" (24 + j)) =
    wordFrom (c₂.toEip params.sG2Prepared⁻¹).data.toList (32 * j)

/-- **The typed check is the equation that the contract asks for**: the right point against the
    inverse of `nG2Prepared`, the left point against the inverse of `sG2Prepared`. From
    `rustPairingCheck_iff_spec`. It is `batchedPairingCheck_iff_contract` for points that are
    already batched. -/
theorem checkT_iff_contract (params : ParamsVerifierKZG G₁ G₂) (k : PairIn G₁) :
    checkT params k ↔
      P.e (Additive.ofMul k.rhs) (Additive.ofMul params.nG2Prepared⁻¹) +
        P.e (Additive.ofMul k.lhs) (Additive.ofMul params.sG2Prepared⁻¹) = 0 := by
  unfold checkT
  rw [rustPairingCheck_iff_spec params params.nG2Prepared⁻¹ (inv_inv _).symm, ofMul_inv
    params.sG2Prepared, map_neg, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-! ### The helper's body -/

/-- **The output slot of a call with one output word holds the answer**, when the answer is the 32
    bytes of the word `w`. -/
theorem setOut_word (σ : Store) (io : Midfall.Ir.CallIO) (ho : io.outW = 1) (w : U256) :
    Store.setOut σ io (wordBytes w) (.mem io.outR io.outI) = w := by
  show (if io.outR = io.outR ∧ io.outI ≤ io.outI ∧ io.outI < io.outI + io.outW then _ else _) = _
  rw [ite_eq_left ⟨rfl, Nat.le_refl _, by omega⟩, Midfall.Ir.CallIO.answer,
    Midfall.Proofs.Yul.Bytes.overlay_same_len, Nat.sub_self, Nat.mul_zero,
    Midfall.Proofs.Yul.Bytes.wordFrom_wordBytes]
  rw [Midfall.Proofs.Yul.Bytes.wordsBytes_length, ho]
  simp [wordBytes]

/-- The variables of the helper's body: the flag, the two addresses `a` and `b`, and the result. -/
def ecVars (a b ret : U256) : Vars :=
  [("success", 1), ("lhs_mptr", a), ("rhs_mptr", b), ("ret", ret)]

/-- The static data of the helper's call: 24 words of the region `pair` from word `f` on, and the
    answer over the first of them. -/
def ecIO (f : ℕ) : Midfall.Ir.CallIO :=
  Midfall.Ir.PCallIO.toCallIO
    { addr := 0x0f, inE := pv "scratch", inR := "pair", inI := f, inW := 24,
      outE := pv "scratch", outR := "pair", outI := f, outW := 1 }

/-- The store after the four copies of the helper: at word `f` of the region `pair`, the point at
    `data[il …]`, the first point of `G₂` of the key, the point at `data[ir …]`, the second one. -/
def ecFill (f il ir : ℕ) (σ : Store) : Store :=
  (((σ.setM "pair" f "data" il 4).setM "pair" (f + 4) "vk" 16 8).setM "pair" (f + 12) "data" ir
    4).setM "pair" (f + 16) "vk" 24 8

/-- **What the precompile answers on the frame of the helper**: one word, 1 when
    `e(R1, Q1) + e(R2, Q2) = 0` and 0 otherwise.

    Hypotheses: `h1`, `h2`, the encodings in `G₂` have 256 bytes; `hR1`, `hR2`, the points `R1`,
    `R2` are in `data`; `hQ1`, `hQ2`, the points `Q1`, `Q2` are in the key. -/
theorem ecFill_answer (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (σ : Store) (f il ir : ℕ) (R1 R2 : G₁) (Q1 Q2 : G₂)
    (h1 : (c₂.toEip Q1).size = 256) (h2 : (c₂.toEip Q2).size = 256)
    (hR1 : RepPt g1 "data" il R1 σ) (hR2 : RepPt g1 "data" ir R2 σ)
    (hQ1 : ∀ j < 8, σ (.mem "vk" (16 + j)) = wordFrom (c₂.toEip Q1).data.toList (32 * j))
    (hQ2 : ∀ j < 8, σ (.mem "vk" (24 + j)) = wordFrom (c₂.toEip Q2).data.toList (32 * j)) :
    ∃ w : U256, Pc (BitVec.ofNat 256 0x0f)
        (wordsBytes (fun j => ecFill f il ir σ (.mem "pair" (f + j))) 24) = some (wordBytes w) ∧
      (w = 1 ∨ w = 0) ∧ (w = 1 ↔ P.e (Additive.ofMul R1) (Additive.ofMul Q1) +
        P.e (Additive.ofMul R2) (Additive.ofMul Q2) = 0) := by
  -- the four copies
  set σ₁ := σ.setM "pair" f "data" il 4 with e₁
  have f₁ : ∀ k, ¬ regionW "pair" f 4 k → σ₁ k = σ k := setM_frame _ _ _ _ _ _
  set σ₂ := σ₁.setM "pair" (f + 4) "vk" 16 8 with e₂
  have f₂ : ∀ k, ¬ regionW "pair" (f + 4) 8 k → σ₂ k = σ₁ k := setM_frame _ _ _ _ _ _
  set σ₃ := σ₂.setM "pair" (f + 12) "data" ir 4 with e₃
  have f₃ : ∀ k, ¬ regionW "pair" (f + 12) 4 k → σ₃ k = σ₂ k := setM_frame _ _ _ _ _ _
  set σ₄ := σ₃.setM "pair" (f + 16) "vk" 24 8 with e₄
  have f₄ : ∀ k, ¬ regionW "pair" (f + 16) 8 k → σ₄ k = σ₃ k := setM_frame _ _ _ _ _ _
  have e : ecFill f il ir σ = σ₄ := rfl
  rw [e]
  have r₁ : RepPt g1 "pair" f R1 σ₁ := RepPt.copy hR1
  have r₂ : ∀ j < 8, σ₂ (.mem "pair" (f + 4 + j)) =
      wordFrom (c₂.toEip Q1).data.toList (32 * j) := fun j hj => by
    refine (ite_eq_left ⟨rfl, by omega, by omega⟩).trans ?_
    rw [Nat.add_sub_cancel_left, f₁ _ (by simp [regionW_mem]), hQ1 j hj]
  have r₃ : RepPt g1 "pair" (f + 12) R2 σ₃ :=
    RepPt.copy ((hR2.frame f₁ fun j hj => by simp [regionW_mem]).frame f₂
      fun j hj => by simp [regionW_mem])
  have r₄ : ∀ j < 8, σ₄ (.mem "pair" (f + 16 + j)) =
      wordFrom (c₂.toEip Q2).data.toList (32 * j) := fun j hj => by
    refine (ite_eq_left ⟨rfl, by omega, by omega⟩).trans ?_
    rw [Nat.add_sub_cancel_left, f₃ _ (by simp [regionW_mem]), f₂ _ (by simp [regionW_mem]),
      f₁ _ (by simp [regionW_mem]), hQ2 j hj]
  -- a later copy does not touch what an earlier one wrote
  exact pairing_answer hP hH hc R1 R2 Q1 Q2 h1 h2 (fun j => σ₄ (.mem "pair" (f + j)))
    (fun j hj => by
      rw [← r₁ j hj, f₄ _ (by simp only [regionW_mem]; omega),
        f₃ _ (by simp only [regionW_mem]; omega), f₂ _ (by simp only [regionW_mem]; omega)])
    (fun j hj => by
      rw [← r₂ j hj, ← Nat.add_assoc, f₄ _ (by simp only [regionW_mem]; omega),
        f₃ _ (by simp only [regionW_mem]; omega)])
    (fun j hj => by
      rw [← r₃ j hj, ← Nat.add_assoc, f₄ _ (by simp only [regionW_mem]; omega)])
    (fun j hj => by rw [← r₄ j hj, ← Nat.add_assoc])

/-- **The meaning of the body of `ec_pairing`**, called with `success = 1`.

    In words: with the points `R1`, `R2` in `data` and the two points `Q1`, `Q2` of `G₂` in the key,
    the body ends with the result 1 when `e(R1, Q1) + e(R2, Q2) = 0`, and reverts when not. The
    variable `scratch` is still there at the end of the body; the call drops it. -/
theorem ecPairing_sem (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (S : Midfall.Ir.PairingPlan) (σ : Store)
    (il ir s : ℕ) (a b : U256) (R1 R2 : G₁) (Q1 Q2 : G₂) (h1 : (c₂.toEip Q1).size = 256)
    (h2 : (c₂.toEip Q2).size = 256) (hR1 : RepPt g1 "data" il R1 σ)
    (hR2 : RepPt g1 "data" ir R2 σ)
    (hQ1 : ∀ j < 8, σ (.mem "vk" (16 + j)) = wordFrom (c₂.toEip Q1).data.toList (32 * j))
    (hQ2 : ∀ j < 8, σ (.mem "vk" (24 + j)) = wordFrom (c₂.toEip Q2).data.toList (32 * j)) :
    (P.e (Additive.ofMul R1) (Additive.ofMul Q1) +
        P.e (Additive.ofMul R2) (Additive.ofMul Q2) = 0 →
      ∃ σ', semL C env (Oracle.ordinary Pc) (Midfall.Ir.ecPairingI S il ir s) (ecVars a b 0) σ =
        .next (("scratch", BitVec.ofNat 256 S.framePtr) :: ecVars a b 1) σ') ∧
    (¬ P.e (Additive.ofMul R1) (Additive.ofMul Q1) +
        P.e (Additive.ofMul R2) (Additive.ofMul Q2) = 0 →
      semL C env (Oracle.ordinary Pc) (Midfall.Ir.ecPairingI S il ir s) (ecVars a b 0) σ =
        .reject) := by
  set f := lowIx S.lowMptr S.framePtr with hf
  obtain ⟨w, hw, h01, hiff⟩ :=
    ecFill_answer hP hH hc σ f il ir R1 R2 Q1 Q2 h1 h2 hR1 hR2 hQ1 hQ2
  rw [← hiff]
  -- the statements up to the call, for either answer
  set σ₁ := Store.setOut (ecFill f il ir σ) (ecIO f) (wordBytes w) with e₁
  have hrun : semL C env (Oracle.ordinary Pc) (Midfall.Ir.ecPairingI S il ir s) (ecVars a b 0) σ =
      semL C env (Oracle.ordinary Pc)
        (toACodeL [.ifNZ (.op1 .iszero (pv "ret")) [.revert0] true, .assign "ret" (pd 1)])
        (("scratch", BitVec.ofNat 256 S.framePtr) :: ecVars a b w) σ₁ := by
    unfold Midfall.Ir.ecPairingI Midfall.Ir.ecPairingPF
    simp only [toACodeL]
    refine (semL_cons_next _ (V' := ecVars a b 1) (σ' := σ) ?_).trans ?_
    · simp [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem, Midfall.Ir.AExpr.eval,
        ecVars, look_cons, vset]
    refine (semL_cons_next _ (V' := ecVars a b 1) (σ' := σ) ?_).trans ?_
    · simp [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem, Midfall.Ir.AExpr.eval,
        ecVars, look_cons, Midfall.Ir.Op1.eval, YulSemantics.EVM.b2w]
    set V : Vars := ("scratch", BitVec.ofNat 256 S.framePtr) :: ecVars a b 1 with hV
    refine (semL_cons_next _ (V' := V) (σ' := σ) rfl).trans ?_
    iterate 4 refine (semL_cons_next _ (V' := V) rfl).trans ?_
    refine (semL_cons_next _ (V' := V) (σ' := σ₁) ?_).trans ?_
    · have hok : (ecIO f).lenOk (wordBytes w) = true := by
        simp [Midfall.Ir.CallIO.lenOk, wordBytes, ecIO, Midfall.Ir.PCallIO.toCallIO]
      show (match Pc (BitVec.ofNat 256 0x0f)
        (wordsBytes (fun j => ecFill f il ir σ (.mem "pair" (f + j))) 24) with
        | none => _
        | some out => _) = _
      rw [hw]
      show Midfall.Ir.Res.next (vset V "ret" (YulSemantics.EVM.b2w ((ecIO f).lenOk (wordBytes w))))
        σ₁ = _
      rw [hok]
      exact congrArg (Midfall.Ir.Res.next · σ₁) (vset_self V "ret" _ (by
        simp [hV, ecVars, look_cons, YulSemantics.EVM.b2w]))
    refine semL_cons_next _ ?_
    have hσ : σ₁ (.mem "pair" f) = w := setOut_word _ (ecIO f) rfl w
    have hand : (1 : U256) &&& w = w := by rcases h01 with rfl | rfl <;> decide
    simp only [PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem, Midfall.Ir.AExpr.eval,
      ← hf]
    rw [hσ, show look V "ret" = some 1 by simp [hV, ecVars, look_cons]]
    show Midfall.Ir.Res.next (vset V "ret" (1 &&& w)) σ₁ = _
    rw [hand]
    simp [hV, ecVars, vset]
  rw [hrun]
  -- the test of the answer
  have h10 : (1 : U256) ≠ 0 := by decide
  constructor
  · rintro rfl
    refine ⟨σ₁, ?_⟩
    simp [toACodeL, semL, PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
      Midfall.Ir.AExpr.eval, ecVars, look_cons, Midfall.Ir.Op1.eval, YulSemantics.EVM.b2w, vset]
  · intro h
    obtain rfl : w = 0 := h01.resolve_left h
    simp [toACodeL, semL, PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
      Midfall.Ir.AExpr.eval, ecVars, look_cons, Midfall.Ir.Op1.eval, YulSemantics.EVM.b2w]

/-! ### The verdict -/

/-- The test of `success` passes when the flag is 1. -/
theorem requireSuccess_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store)
    (hV : look V "success" = some 1) :
    (Midfall.Ir.requireSuccess).toACode.sem C env ω V σ = .next V σ := by
  simp [Midfall.Ir.requireSuccess, PCode.toACode, Midfall.Ir.PExpr.toAExpr, Midfall.Ir.ACode.sem,
    Midfall.Ir.AExpr.eval, hV, Midfall.Ir.Op1.eval, YulSemantics.EVM.b2w]

/-- **The end of the contract is the verdict of `checkT`.**

    Reading: from a store with the two points and the two `G₂` constants, the code after the
    batching returns the word 1 when the pairing check holds, and reverts when it does not. The
    first statement, the test of `success`, passes because the flag is 1.

    `ec_pairing` takes the **right** point first, against `G2_BASE`, and the left point against
    `NEG_S_G2_BASE`: `checkT_iff_contract`.

    `hF`: the helper table has the printed `ec_pairing` (the certified emitter builds it so; the
    entry does not depend on the call site, `ecPairingPF_sig`). `h1`, `h2`: see `pairing_answer`. -/
theorem verdict_refines (C : Ctx) (env : ExecEnv) (p : Plan) (params : ParamsVerifierKZG G₁ G₂)
    (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1)
    (h1 : (c₂.toEip params.nG2Prepared⁻¹).size = 256)
    (h2 : (c₂.toEip params.sG2Prepared⁻¹).size = 256)
    (hF : C.F.lookup "ec_pairing" = some (Midfall.Ir.ecPairingPF p.pairing 0 0 0).sig.2)
    (site : ℕ) :
    RefinesVerdict (fun k σ => RepPair g1 p k σ ∧ RepG2 c₂ params σ) (checkT params)
      (semL C env (Oracle.ordinary Pc) (verdictC p site)) := by
  rintro k V σ ⟨hs, hr⟩ ⟨⟨hL, hR⟩, hG⟩
  rw [checkT_iff_contract]
  set S := p.pairing with hS
  set rhs := Midfall.Ir.pairingRhsSlot S.challengeMptr S.thetaMptr with hrhs
  set lhs := Midfall.Ir.pairingLhsSlot S.challengeMptr S.thetaMptr with hlhs
  set n := if p.acc.isSome then site + 4 else site with hn
  set a : U256 := BitVec.ofNat 256 rhs.addr with ha
  set b : U256 := BitVec.ofNat 256 lhs.addr with hb
  obtain ⟨hyes, hno⟩ := ecPairing_sem hP hH hc C env S σ rhs.ix lhs.ix n a b k.rhs k.lhs
    params.nG2Prepared⁻¹ params.sG2Prepared⁻¹ h1 h2 hR hL hG.g2 hG.negSG2
  -- the call, from the result of the body
  have hcall : ((PCode.call false ["success"] "ec_pairing" [pv "success", rhs.e, lhs.e]
      (Midfall.Ir.ecPairingI S rhs.ix lhs.ix n)).toACode).sem C env (Oracle.ordinary Pc) V σ =
      match Midfall.Ir.blockRes (ecVars a b 0) (semL C env (Oracle.ordinary Pc)
        (Midfall.Ir.ecPairingI S rhs.ix lhs.ix n) (ecVars a b 0) σ) with
      | .next Ve σ' | .leave Ve σ' => .next (vset V "success" ((look Ve "ret").getD 0)) σ'
      | .reject => .reject
      | .returned w σ' => .returned w σ' := by
    have hV : Midfall.Ir.fnEnv (Midfall.Ir.ecPairingPF S 0 0 0).sig.2
        ([pv "success", rhs.e, lhs.e].map fun e => e.toAExpr.eval env V σ) = ecVars a b 0 := by
      show [("success", (look V "success").getD 0), ("lhs_mptr", a), ("rhs_mptr", b),
        ("ret", 0)] = _
      rw [hs]
      rfl
    simp only [PCode.toACode, Midfall.Ir.ACode.sem, hF, List.map_map]
    rw [← hV]
    rfl
  -- the three pieces in a row
  have hrun : semL C env (Oracle.ordinary Pc) (verdictC p site) V σ =
      semL C env (Oracle.ordinary Pc) ((PCode.call false ["success"] "ec_pairing"
        [pv "success", rhs.e, lhs.e] (Midfall.Ir.ecPairingI S rhs.ix lhs.ix n)).toACode ::
          toACodeL (Midfall.Ir.finalPC S.lowMptr)) V σ :=
    semL_cons_next _ (requireSuccess_sem C env _ V σ hs)
  constructor
  · intro h
    obtain ⟨σ', hb'⟩ := hyes h
    rw [hb'] at hcall
    have hret : Midfall.Ir.blockRes (ecVars a b 0)
        (.next (("scratch", BitVec.ofNat 256 S.framePtr) :: ecVars a b 1) σ') =
        .next (ecVars a b 1) σ' :=
      congrArg (Midfall.Ir.Res.next · σ') (restoreV_cons _ _ _ rfl)
    rw [hret] at hcall
    refine ⟨σ'.set (.mem "out" 0) (BitVec.ofNat 256 1), ?_⟩
    rw [hrun, semL_cons_next _ hcall]
    simp [Midfall.Ir.finalPC_toACode, semL, Midfall.Ir.ACode.sem, Midfall.Ir.AExpr.eval, Store.set]
  · intro h
    rw [hno h] at hcall
    rw [hrun]
    simp only [semL, hcall, blockRes_reject]

end

end Midfall.Proofs.Algebra.Stages
