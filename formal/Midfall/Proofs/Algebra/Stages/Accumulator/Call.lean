import Midfall.Proofs.Algebra.Stages.Accumulator.Typed

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Call: a pair in the scratch and its multiplication

## Purpose
One pair of the validator: the point and the scalar are copied to the scratch, and the precompile
`0x0c` writes the product over the point, behind the test `if out`. Layer: algebra (SPEC §10),
part 1, group W1 of docs/STAGES.md.

## Main definitions
* `pairPut`: the store after the copy of the point and the store of the scalar.

## Main statements
* `pairPut_point`, `pairPut_scalar`, `pairPut_other`: what is in the scratch, and what is kept.
* `setOut_point`: an answer with the form of a point leaves the point in the output words.
* `msm_call`: **the call of `0x0c` on a pair of words.**
* `msm_guarded`: the same behind `if out`.

## Proof strategy
The input of the call is five words: the bytes of the first four, then the scalar's canonical form
(`wordBytes_wd`). `msm1_answer` gives the answer or the failure. A failed call sets its variable to
0 and changes no memory word; the length test of a good answer passes, because the form of a point
has 128 bytes.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws`, as hypotheses.

## Not covered
The store after a failed call: the section is rejected then, so nothing reads it.

## References
`Midfall/Ir/Sem.lean` (`ACode.sem`, `Store.setOut`, `Store.setM`); `Opening/CallsWords.lean`
(`flagCall_point`, the same on the good path only).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars ACode AExpr CallIO semL look vset av al)
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages.Acc

/-! ### The pair in the scratch -/

/-- The store after a pair is written: the point's words `data[i …]` and the scalar's word `v`, at
    `inv[a …]`. -/
def pairPut (σ : Store) (a i : ℕ) (v : U256) : Store :=
  (Store.setM σ "inv" a "data" i 4).set (.mem "inv" (a + 4)) v

/-- The point of the pair is the point of the slot. -/
theorem pairPut_point (σ : Store) (a i : ℕ) (v : U256) {j : ℕ} (hj : j < 4) :
    pairPut σ a i v (.mem "inv" (a + j)) = σ (.mem "data" (i + j)) := by
  have h1 : j ≠ 4 := by omega
  have h2 : a ≤ a + j ∧ a + j < a + 4 := by omega
  simp [pairPut, Store.set, Store.setM, h1, h2]

/-- The scalar of the pair. -/
theorem pairPut_scalar (σ : Store) (a i : ℕ) (v : U256) :
    pairPut σ a i v (.mem "inv" (a + 4)) = v := by
  simp [pairPut, Store.set]

/-- The slots outside the pair are unchanged. -/
theorem pairPut_other (σ : Store) (a i : ℕ) (v : U256) (k : Slot)
    (hk : ∀ j < 5, k ≠ .mem "inv" (a + j)) : pairPut σ a i v k = σ k := by
  have h4 := hk 4 (by omega)
  rw [pairPut, Store.set, ite_eq_right h4]
  cases k with
  | var x => rfl
  | mem q j =>
      refine ite_eq_right fun h => ?_
      obtain ⟨rfl, h1, h2⟩ := h
      exact hk (j - a) (by omega) (by rw [Nat.add_sub_cancel' h1])

section Call
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

omit [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
/-- **An answer with the form of a point leaves the point in the output words.** Its length is the
    expected one, and the slots outside the four output words are unchanged. -/
theorem setOut_point (hc : G1CodecLaws g1) (σ : Store) (io : CallIO) (hw : io.outW = 4) (Q : G₁) :
    io.lenOk (g1.toEip Q).data.toList = true ∧
      RepPt g1 io.outR io.outI Q (Store.setOut σ io (g1.toEip Q).data.toList) ∧
      ∀ k, (∀ j < 4, k ≠ .mem io.outR (io.outI + j)) →
        Store.setOut σ io (g1.toEip Q).data.toList k = σ k := by
  have hlen : (g1.toEip Q).data.toList.length = 128 := hc.eipWidth Q
  refine ⟨by simp [CallIO.lenOk, hlen, hw], ?_, ?_⟩
  · intro j hj
    have hj' : io.outI ≤ io.outI + j ∧ io.outI + j < io.outI + io.outW := by omega
    show (if io.outR = io.outR ∧ io.outI ≤ io.outI + j ∧ io.outI + j < io.outI + io.outW then _
      else _) = _
    rw [ite_eq_left ⟨rfl, hj'⟩, CallIO.answer, overlay_same_len, Nat.add_sub_cancel_left]
    · rfl
    · rw [wordsBytes_length, hlen]
      show 128 = 32 * io.outW
      rw [hw]
  · intro k hk
    cases k with
    | var x => rfl
    | mem q j =>
        refine ite_eq_right fun h => ?_
        obtain ⟨rfl, h1, h2⟩ := h
        exact hk (j - io.outI) (by omega) (by rw [Nat.add_sub_cancel' h1])

/-- **The multiplication of a pair, on words.**

    In words: the call reads four words `ws` and the word of the scalar `s`, and writes four words.
    It ends normally in every case. Its variable `x` becomes 1 if the four words are the form of an
    element (`ptAt`), else 0. In the first case the output words hold `s` times the element, and
    every other slot is unchanged.

    It says nothing of the store when `x` is 0. Used by `msm_guarded`. -/
theorem msm_call (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (site : ℕ) (x : String)
    (io : CallIO) (ha : io.addr = 0x0c) (hi : io.inW = 5) (ho : io.outW = 4) (ws : ℕ → U256)
    (s : Fr r) (h : ∀ j < 4, σ (.mem io.inR (io.inI + j)) = ws j)
    (h4 : σ (.mem io.inR (io.inI + 4)) = wd s) :
    ∃ σ', (ACode.callFlag site x io).sem C env (.ordinary Pc) V σ =
        .next (vset V x (b2w (ptAt g1 ws).isSome)) σ' ∧
      ∀ Q, ptAt g1 ws = some Q → RepPt g1 io.outR io.outI (gsmul s Q) σ' ∧
        ∀ k, (∀ j < 4, k ≠ .mem io.outR (io.outI + j)) → σ' k = σ k := by
  have hin : io.input σ = (fourBytes ws ++ frToInputBE s).data.toList := by
    have h1 : wordsBytes (fun j => σ (.mem io.inR (io.inI + j))) 4 = wordsBytes ws 4 := by
      simp only [wordsBytes, List.range_succ, List.range_zero, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, h 0 (by omega), h 1 (by omega), h 2 (by omega),
        h 3 (by omega)]
    have h2 : wordsBytes (fun j => σ (.mem io.inR (io.inI + (4 + j)))) 1 = wordBytes (wd s) := by
      simp [wordsBytes, h4]
    rw [CallIO.input, hi, show 5 = 4 + 1 from rfl, wordsBytes_add, h1, h2, wordBytes_wd]
    simp [fourBytes]
  have hans := msm1_answer hP hH hc (fourBytes ws) (fourBytes_size ws) s
  rw [← hin, show g1.ofEip? (fourBytes ws) = ptAt g1 ws from rfl] at hans
  rw [ACode.sem, Oracle.ordinary, ha, hans]
  cases hp : ptAt g1 ws with
  | none => exact ⟨_, rfl, fun Q hQ => by cases hQ⟩
  | some Q =>
      obtain ⟨e1, e2, e3⟩ := setOut_point hc σ io ho (gsmul s Q)
      refine ⟨Store.setOut σ io (g1.toEip (gsmul s Q)).data.toList, ?_, fun Q' hQ' => ?_⟩
      · exact congrArg (fun b => Midfall.Ir.Res.next (vset V x (b2w b)) _) e1
      · cases hQ'; exact ⟨e2, e3⟩

/-- **The multiplication behind its guard `if out`.**

    In words: `out` is the truth value `o`. After the statement it is `o` and "the four words are an
    element". With `o` false nothing happens. With `o` true, see `msm_call`. Used by `side_call`. -/
theorem msm_guarded (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds g1 c₂ product)
    (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv) (V : Vars) (σ : Store) (site : ℕ)
    (io : CallIO) (ha : io.addr = 0x0c) (hi : io.inW = 5) (ho : io.outW = 4) (ws : ℕ → U256)
    (s : Fr r) (h : ∀ j < 4, σ (.mem io.inR (io.inI + j)) = ws j)
    (h4 : σ (.mem io.inR (io.inI + 4)) = wd s) (o : Bool) (hout : look V "out" = some (b2w o)) :
    ∃ σ', (ACode.ifNZ (av "out") [.callFlag site "out" io]).sem C env (.ordinary Pc) V σ =
        .next (vset V "out" (b2w (o && (ptAt g1 ws).isSome))) σ' ∧
      (o = true → ∀ Q, ptAt g1 ws = some Q → RepPt g1 io.outR io.outI (gsmul s Q) σ' ∧
        ∀ k, (∀ j < 4, k ≠ .mem io.outR (io.outI + j)) → σ' k = σ k) := by
  have hv : (av "out").eval env V σ = b2w o := by rw [AExpr.eval, hout]; rfl
  cases o with
  | false =>
      refine ⟨σ, ?_, fun h => absurd h (by decide)⟩
      rw [ACode.sem, hv, ite_eq_right (by decide), Bool.false_and, vset_self _ _ _ hout]
  | true =>
      obtain ⟨σ', h1, h2⟩ := msm_call hP hH hc C env V σ site "out" io ha hi ho ws s h h4
      refine ⟨σ', ?_, fun _ => h2⟩
      rw [ACode.sem, hv, ite_eq_left (by decide), semL_single, h1, blockRes_next, Bool.true_and,
        restoreV_same _ _ (vset_length _ _ _)]

end Call

end Midfall.Proofs.Algebra.Stages
