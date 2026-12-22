import Midfall.Ir.Blocks.Shell
import Midfall.Ir.Blocks.AbiShape
import Midfall.Proofs.Lowering.Shell.Blocks

/-!
# Midfall.Proofs.Lowering.Shell.ShapeChecks: the generated checks imply solc's decoder's

## Purpose
solc's argument decoder runs before the generated code, and reverts when one of its nine checks
fails. The generated code does not mention these checks; it makes its own, on fixed calldata
positions. This file shows that whenever the generated checks pass, solc's pass too, so the decoder
never rejects a call the generated code would accept. It gives the field `GenFacts.decoder` for
every contract whose two blocks start as the generator's builders make them. Layer: the lowering
proofs (SPEC §3, §12).

## Main definitions
None. The two conditions `ACode.straight` and `VkLoadPlan.AbiOk` are in
`Midfall.Ir.Blocks.AbiShape`.

## Main statements
* `decoder_of_shape`: the field `GenFacts.decoder`.

## Proof strategy
If the meaning returns, it did not reject, so every guard on the way was passed. `straight_split`
reads this off a list of straight statements: what follows it returns too, from some variables and
store. The calldata is the same at every point, so nothing needs to be known about these. The first
block's guard and the three comparisons of the key section's last part give the five equations of
`decoderOk_of_shape`.

## Assumptions
None beyond the hypotheses of `decoder_of_shape`.

## Not covered
The converse: solc's decoder accepts encodings that the generated checks refuse.

## References
SPEC §12. `Midfall.Ir.Blocks.abiGuardPC` (`templates/contracts/Halo2Verifier.sol:75-77`),
`Midfall.Ir.Blocks.vkAbiPC` (`templates/partials/verifier/VkLoading.yul:102-112`); Rust:
`artifacts.rs:252-254` (the calldata positions).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul
open Midfall.Spec (Artifacts Call GenInput)

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- A straight statement ends normally or rejects. -/
theorem straight_sem {p : ACode} (h : p.straight = true) (V : Vars) (σ : Store) :
    (∃ V' σ', p.sem C env ω V σ = .next V' σ') ∨ p.sem C env ω V σ = .reject := by
  unfold ACode.straight at h
  split at h
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · simp only [ACode.sem]; split <;> exact Or.inl ⟨_, _, rfl⟩
  · simp only [ACode.sem, semL, blockRes]
    split
    · exact Or.inr rfl
    · exact Or.inl ⟨_, _, rfl⟩
  · cases h

/-- **If a list does not reject, its straight start ends normally**, and what follows has the
    result of the whole, from the variables and store the start ends with. -/
theorem straight_split (q : List ACode) :
    ∀ (p : List ACode) {V : Vars} {σ : Store}, p.all ACode.straight = true →
      semL C env ω (p ++ q) V σ ≠ .reject →
      ∃ V1 σ1, semL C env ω p V σ = .next V1 σ1 ∧
        semL C env ω (p ++ q) V σ = semL C env ω q V1 σ1
  | [], V, σ, _, _ => ⟨V, σ, rfl, rfl⟩
  | x :: p, V, σ, hp, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [List.cons_append, semL] at h ⊢
      rcases straight_sem (C := C) (env := env) (ω := ω) hp.1 V σ with ⟨V', σ1, hx⟩ | hx
      · rw [hx] at h ⊢; exact straight_split q p hp.2 h
      · rw [hx] at h; exact absurd rfl h

/-- **A guard was passed.** If a guard followed by `q` does not reject, its condition is 0 and the
    result is that of `q`. -/
theorem guard_passed {e : AExpr} {q : List ACode} {V : Vars} {σ : Store}
    (h : semL C env ω (.ifNZ e [.revert0] :: q) V σ ≠ .reject) :
    e.eval env V σ = 0 ∧ semL C env ω (.ifNZ e [.revert0] :: q) V σ = semL C env ω q V σ := by
  have h0 : e.eval env V σ = 0 := by
    by_contra hne
    simp only [semL, ACode.sem, ne_eq, hne, not_false_eq_true, ite_true, blockRes,
      not_true_eq_false] at h
  exact ⟨h0, by simp only [semL, ACode.sem, ne_eq, h0, not_true_eq_false, ite_false]⟩

/-- The variable read right after an assignment to it is the assigned value, if it is not 0. (An
    assignment to a variable that is not bound does nothing, and reading it gives 0.) -/
theorem vset_ne_zero {V : Vars} {x : String} {v : U256}
    (h : (look (vset V x v) x).getD 0 ≠ 0) : v ≠ 0 := by
  by_cases hx : x ∈ V.map Prod.fst
  · rwa [look_vset_same V x v hx] at h
  · refine absurd ?_ h
    have : ∀ V : Vars, x ∉ V.map Prod.fst → look (vset V x v) x = none := by
      intro V
      induction V with
      | nil => intro _; rfl
      | cons p V ih =>
          intro hn
          simp only [List.map_cons, List.mem_cons, not_or] at hn
          simp only [vset, ite_eq_right (Ne.symm hn.1), look_cons]
          exact ih hn.2
    rw [this V hx]; rfl

/-- A comparison's word is not 0 only if the comparison holds. -/
theorem b2w_ne_zero {b : Bool} (h : b2w b ≠ 0) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- `and(b, eq)` is not 0 only if `b` is not 0 and the comparison holds. -/
theorem and_b2w_ne_zero {a : U256} {b : Bool} (h : a &&& b2w b ≠ 0) : a ≠ 0 ∧ b = true := by
  cases b
  · exact absurd (by simp [b2w]) h
  · exact ⟨fun ha => h (by rw [ha]; simp), rfl⟩

/-- An assignment, then the rest. -/
theorem semL_assign (x : String) (e : AExpr) (q : List ACode) (V : Vars) (σ : Store) :
    semL C env ω (.assign x e :: q) V σ = semL C env ω q (vset V x (e.eval env V σ)) σ := by
  simp only [semL, ACode.sem]

/-- **What the key section's last part checks.** If it does not reject, the proof's length, the
    number of public inputs and the calldata's size are the plan's. The variable `success` may hold
    anything before: each comparison is folded into it and the guard needs it not to be 0. -/
theorem vkAbi_checks (P : VkLoadPlan) {V : Vars} {σ : Store}
    (h : semL C env ω (toACodeL (vkAbiPC P)) V σ ≠ .reject) :
    BitVec.ofNat 256 P.proofLen = wordFrom env.calldata (BitVec.ofNat 256 P.proofLenC).toNat ∧
    BitVec.ofNat 256 P.numInstances =
      wordFrom env.calldata (BitVec.ofNat 256 P.numInstanceC).toNat ∧
    BitVec.ofNat 256 env.calldata.length =
      BitVec.ofNat 256 P.instanceC + BitVec.ofNat 256 (32 * P.numInstances) := by
  rw [vkAbiPC_toACode] at h
  -- Strategy: pass the guard, then unfold `success` from the last assignment to the first.
  simp only [requireSuccessP, semL_assign] at h
  have h := (guard_passed h).1
  simp only [AExpr.eval, Op1.eval, Op2.eval, b2w_eq_zero] at h
  have h := of_decide_eq_false h
  have h3 := and_b2w_ne_zero (vset_ne_zero h)
  have h2 := and_b2w_ne_zero (vset_ne_zero h3.1)
  have h1 := and_b2w_ne_zero (vset_ne_zero h2.1)
  exact ⟨of_decide_eq_true h1.2, of_decide_eq_true h2.2, of_decide_eq_true h3.2⟩

end

/-- **The generated checks imply the decoder's.** Reading guide:
    * Statement: for a contract `A` whose code starts as below, whenever the meaning accepts a call,
      the calldata passes solc's nine argument checks. This is the field `GenFacts.decoder`.
    * What is assumed of the code: the first block is the builder's head guard, for the calldata
      position `P.numInstanceC` (`hhead`); the main code is `pre`, then the key section's block for
      the plan `P`, then anything (`hcode`); `pre` is made of `let`s, assignments, key copies and
      guards that revert (`hpre`). In the generator's contracts `pre` is the layout guard, for the
      `raised` layout, then `let r` and `let success`.
    * What is assumed of the plan: `hP`, its calldata positions are those of the canonical encoding
      for a proof of `P.proofLen` bytes, and the calldata is shorter than `2^64` bytes. The other
      fields of the plan (key address, hash, header values) play no role.
    * Why `pre` is restricted: code that could return before the key section would accept calls
      whose arguments nobody checked.
    * It does not say: that calldata accepted by the decoder passes the generated checks. That is
      false: the decoder accepts bytes after the arguments, and arguments in another order.
    * The chain state need not be linked, and the check need not accept the code.
    * Used by `genFacts_of_assemble_shape`. -/
theorem decoder_of_shape {A : Artifacts} (P : VkLoadPlan) (hP : P.AbiOk)
    (hhead : A.headCode = toACodeL (abiGuardPC P.numInstanceC))
    {pre rest : List ACode} (hpre : pre.all ACode.straight = true)
    (hcode : A.code = pre ++ (vkLoadPC P).toACode :: rest)
    (fmp : U256) (W : ExecEnv) (Pr : Precompiles) (H : Midfall.Halo2.Hash) (call : Call)
    (hacc : Midfall.Spec.Meaning.Accepts A fmp W Pr H call) : DecoderOk call.calldata := by
  -- Strategy: (1) the first block's guard; (2) reach the key section's last part: the code before
  -- it and the section's other parts are straight; (3) its three comparisons; (4) the five
  -- equations in the form of `decoderOk_of_shape`.
  obtain ⟨hA, hB, hC, hD⟩ := hP
  -- (1)
  rw [abiGuardPC_toACode] at hhead
  obtain ⟨-, h0, σ, hr⟩ := (meaningAccepts_iff hhead fmp W Pr H call).1 hacc
  simp only [AExpr.eval, Op1.eval, Op2.eval, b2w_eq_zero] at h0
  have h0 := of_decide_eq_false h0
  have h24 := of_decide_eq_true (and_b2w_ne_zero h0).2
  have h4 := of_decide_eq_true (b2w_ne_zero (and_b2w_ne_zero h0).1)
  -- (2)
  rw [hcode] at hr
  obtain ⟨V1, σ1, -, h1⟩ := straight_split _ pre hpre (by rw [hr]; simp)
  rw [hr, vkLoadPC_toACode] at h1
  have hne : semL A.ctx (Midfall.Spec.Shell.callState W H call).env (Oracle.ordinary Pr)
      (toACodeL (vkKeyPC P.vkA P.words P.codehash) ++ toACodeL (vkHeaderPC P) ++
        toACodeL (vkAbiPC P)) V1 σ1 ≠ .reject := by
    intro h
    simp only [semL, ACode.sem, h, blockRes] at h1
    cases h1
  obtain ⟨V2, σ2, -, h2⟩ := straight_split _ _ rfl hne
  rw [h2] at hne
  -- (3)
  obtain ⟨h44, hni, hsz⟩ := vkAbi_checks P hne
  -- (4)
  have hs : ∀ {a : Nat}, a < 2 ^ 256 → (BitVec.ofNat 256 a).toNat = a := fun h => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  rw [hA, hs (by omega)] at h44
  rw [hB, hs (by omega)] at hni
  rw [hC, ← BitVec.ofNat_add] at hsz
  refine decoderOk_of_shape P.proofLen P.numInstances hD h4 ?_ h44.symm hni.symm hsz
  refine h24.trans ?_
  rw [hB, show 0x64 + P.proofLen = (0x60 + P.proofLen) + 4 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end Midfall.Proofs.Lowering
