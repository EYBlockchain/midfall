import Midfall.Proofs.Algebra.Stages.Garbage.Look
import Midfall.Proofs.Algebra.Stages.OpeningRel

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Success: nothing sets `success` back

## Purpose
The contract makes every curve call inside `if success`, and a call that fails sets `success` to 0.
The verdict returns only if `success` is not 0. So every call before it was made and answered.
Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `Backward C env Pc cs`: **if `cs` ends normally with `success` not 0, `success` was not 0
  before.**

## Main statements
* `flagCallIf_takes`: a guarded call that leaves `success` not 0 was made and answered.
* `Backward.of_unnamed`, `Backward.flag`, `Backward.append`, `Backward.block`: the rules.
* `batch_truthy`: **the batching does not set `success` back.** `verdict_truthy`: **the verdict
  returns only if `success` is not 0.**

## Proof strategy
Code that does not name `success` keeps it (`look_next`). A guarded call is read by cases on the
test and on the answer. The batching is a block of statements of these two kinds.

## Assumptions
None. The precompiles are any functions of the input here.

## Not covered
Which points the calls took: `MsmPoints.lean`, `LastMsm.lean`, `PairingPoints.lean`.

## References
`FinalPairing.yul:15-58`, `:78`; `Ir/Blocks/Pairing.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Ir
open Midfall.Gen (Plan)

variable {p : Plan} {C : Ctx} {env : ExecEnv} {ω : Oracle} {Pc : Precompiles}

/-! ### A guarded call -/

/-- **A guarded call that leaves `success` not 0 was made and answered**, and `success` was not 0
    before. The statement of the sub-blocks' three kinds of calls. -/
theorem flagCallIf_takes (site : ℕ) (io : PCallIO) {V V' : Vars} {σ σ' : Store}
    (h : semL C env (.ordinary Pc) [(flagCallIfPC "success" site io).toACode] V σ = .next V' σ')
    (ht : Truthy V') :
    Truthy V ∧ ∃ out, Pc (BitVec.ofNat 256 io.addr)
      (Bytes.wordsBytes (fun j => σ (.mem io.inR (io.inI + j))) io.inW) = some out := by
  rw [semL_single] at h
  change (ACode.ifNZ (.var "success") [.callFlag site "success" io.toCallIO]).sem C env
    (.ordinary Pc) V σ = _ at h
  rw [ACode.sem] at h
  by_cases h0 : (AExpr.var "success").eval env V σ = 0
  · rw [ite_eq_right (not_not_intro h0)] at h
    simp only [Res.next.injEq] at h
    exact absurd (h.1 ▸ h0 : (look V' "success").getD 0 = 0) ht
  · refine ⟨h0, ?_⟩
    rw [ite_eq_left h0] at h
    cases ho : Pc (BitVec.ofNat 256 io.addr)
      (Bytes.wordsBytes (fun j => σ (.mem io.inR (io.inI + j))) io.inW) with
    | some out => exact ⟨out, rfl⟩
    | none =>
        exfalso
        have ho' : (Oracle.ordinary Pc) site (BitVec.ofNat 256 io.toCallIO.addr)
            (io.toCallIO.input σ) = none := ho
        rw [show semL C env (.ordinary Pc) [.callFlag site "success" io.toCallIO] V σ =
          .next (vset V "success" 0) (σ.set ghost 1) by
            rw [semL_single, ACode.sem, ho']] at h
        rw [blockRes_next, restoreV_same _ _ (vset_length V "success" 0)] at h
        simp only [Res.next.injEq] at h
        apply ht
        rw [← h.1]
        have hm : "success" ∈ V.map Prod.fst := by
          by_contra hm
          apply h0
          have : look V "success" = none := by
            unfold look
            rw [Option.map_eq_none_iff, List.find?_eq_none]
            intro x hx he
            exact hm (List.mem_map.mpr ⟨x, hx, by simpa using he⟩)
          change (look V "success").getD 0 = 0
          rw [this]; rfl
        rw [look_vset_same _ _ _ hm]; rfl

/-! ### Code that does not set `success` back -/

/-- **If `cs` ends normally with `success` not 0, then `success` was not 0 before.** -/
def Backward (C : Ctx) (env : ExecEnv) (Pc : Precompiles) (cs : List ACode) : Prop :=
  ∀ V σ V' σ', semL C env (.ordinary Pc) cs V σ = .next V' σ' → Truthy V' → Truthy V

/-- A run through two lists that goes on, cut between them. -/
theorem next_split {a b : List ACode} {V V' : Vars} {σ σ' : Store}
    (h : semL C env ω (a ++ b) V σ = .next V' σ') :
    ∃ V₁ σ₁, semL C env ω a V σ = .next V₁ σ₁ ∧ semL C env ω b V₁ σ₁ = .next V' σ' := by
  rw [semL_append] at h
  cases he : semL C env ω a V σ with
  | next V₁ σ₁ => rw [he] at h; exact ⟨V₁, σ₁, rfl, h⟩
  | «leave» V₁ σ₁ => rw [he] at h; cases h
  | reject => rw [he] at h; cases h
  | returned w σ₁ => rw [he] at h; cases h

/-- **Into a block**: a block that goes on had an inner run that went on, to the same store; a name
    that the block does not declare has the same value at the end of both. -/
theorem block_next {b : List ACode} {V V' : Vars} {σ σ' : Store}
    (h : semL C env ω [.block b] V σ = .next V' σ') :
    ∃ W, semL C env ω b V σ = .next W σ' ∧ ∀ x, x ∉ declsL b → look V' x = look W x := by
  rw [semL_single, ACode.sem] at h
  have hn := next_names C env ω b V σ
  cases he : semL C env ω b V σ with
  | next W σ₁ =>
      rw [he] at h hn
      simp only [blockRes, Res.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨W, rfl, fun x hx => look_block hn hx⟩
  | «leave» W σ₁ => rw [he] at h; cases h
  | reject => rw [he] at h; cases h
  | returned w σ₁ => rw [he] at h; cases h

/-- `Truthy` reads one variable. -/
theorem Truthy.of_look {V W : Vars} (h : Truthy V) (e : look V "success" = look W "success") :
    Truthy W := by unfold Truthy at h ⊢; rwa [← e]

/-- Code that does not name `success` as assigned. -/
theorem Backward.of_unnamed {cs : List ACode} (h : "success" ∉ assignsL cs) :
    Backward C env Pc cs :=
  fun _ _ _ _ hr ht => ht.of_look (look_next h hr)

/-- A guarded call. -/
theorem Backward.flag (site : ℕ) (io : PCallIO) :
    Backward C env Pc [(flagCallIfPC "success" site io).toACode] :=
  fun _ _ _ _ hr ht => (flagCallIf_takes site io hr ht).1

/-- One after the other. -/
theorem Backward.append {a b : List ACode} (ha : Backward C env Pc a) (hb : Backward C env Pc b) :
    Backward C env Pc (a ++ b) := fun V σ V' σ' h ht => by
  obtain ⟨V₁, σ₁, h₁, h₂⟩ := next_split h
  exact ha _ _ _ _ h₁ (hb _ _ _ _ h₂ ht)

/-- A statement that does not name `success`, before a list. -/
theorem Backward.cons {c : ACode} {cs : List ACode} (h : "success" ∉ c.assigns)
    (hc : Backward C env Pc cs) : Backward C env Pc (c :: cs) :=
  Backward.append (a := [c]) (.of_unnamed (by simpa [assignsL] using h)) hc

/-- A guarded call before a list. -/
theorem Backward.flag_cons (site : ℕ) (io : PCallIO) {cs : List ACode}
    (hc : Backward C env Pc cs) :
    Backward C env Pc ((flagCallIfPC "success" site io).toACode :: cs) :=
  Backward.append (a := [_]) (.flag site io) hc

/-- The empty list. -/
theorem Backward.nil : Backward C env Pc [] := .of_unnamed (by simp [assignsL])

/-- A block that does not declare `success`. -/
theorem Backward.block {b : List ACode} (h : Backward C env Pc b) (hd : "success" ∉ declsL b) :
    Backward C env Pc [.block b] := fun V σ V' σ' hr ht => by
  obtain ⟨W, h₁, h₂⟩ := block_next hr
  exact h _ _ _ _ h₁ (ht.of_look (h₂ _ hd))

/-! ### The batching and the verdict -/

/-- One side of the batching: two copies, a store, two guarded calls. -/
theorem fold_backward (b : ℕ) (kzg acc : G1Slot) (t : List Trivia) (s : ℕ) :
    Backward C env Pc (toACodeL (foldAccPC b kzg acc t s)) := by
  simp only [foldAccPC, toACodeL, G1Slot.copyTo]
  refine .cons (by simp [PCode.toACode, ACode.assigns]) ?_
  refine .cons (by simp [PCode.toACode, ACode.assigns]) (.flag_cons _ _ ?_)
  exact .cons (by simp [PCode.toACode, ACode.assigns]) (.flag_cons _ _ .nil)

/-- One side of the batching declares nothing. -/
theorem fold_decls (b : ℕ) (kzg acc : G1Slot) (t : List Trivia) (s : ℕ) :
    declsL (toACodeL (foldAccPC b kzg acc t s)) = [] := rfl

/-- What two lists declare. -/
theorem declsL_append (a b : List ACode) : declsL (a ++ b) = declsL a ++ declsL b := by
  simp [declsL]

/-- **The batching does not set `success` back.** With an accumulator, four guarded calls; without,
    no code. Used by `accepted_facts`. -/
theorem batch_truthy (s : ℕ) {V V' : Vars} {σ σ' : Store}
    (h : semL C env (.ordinary Pc) (batchC p s) V σ = .next V' σ') (ht : Truthy V') :
    Truthy V := by
  unfold batchC at h
  split at h
  · refine Backward.block ?_ ?_ V σ V' σ' h ht
    · rw [toACodeL_append, toACodeL_append]
      refine ((Backward.of_unnamed ?_).append (fold_backward _ _ _ _ _)).append
        (fold_backward _ _ _ _ _)
      simp [toACodeL, PCode.toACode, G1Slot.copyTo, assignsL, ACode.assigns]
    · rw [toACodeL_append, toACodeL_append, declsL_append, declsL_append, fold_decls, fold_decls]
      simp [toACodeL, PCode.toACode, G1Slot.copyTo, declsL, decls]
  · simp only [semL, Res.next.injEq] at h
    rw [h.1]; exact ht

/-- **The verdict returns only if `success` is not 0** (FinalPairing.yul:78). -/
theorem verdict_truthy (s : ℕ) {V : Vars} {σ τ : Store} {w : U256}
    (h : semL C env ω (verdictC p s) V σ = .returned w τ) : Truthy V := by
  intro h0
  unfold verdictC at h
  simp only [semL] at h
  have hs : (requireSuccess.toACode).sem C env ω V σ = .reject := by
    change (ACode.ifNZ (.op1 .iszero (.var "success")) [.revert0]).sem C env ω V σ = _
    have hv : (AExpr.op1 .iszero (.var "success")).eval env V σ = 1 := by
      change YulSemantics.EVM.b2w (decide ((look V "success").getD 0 = 0)) = 1
      rw [decide_eq_true h0]; rfl
    rw [ACode.sem, hv, ite_eq_left (by decide)]
    simp only [semL, ACode.sem, blockRes]
  rw [hs] at h
  cases h

end Midfall.Proofs.Algebra.Stages
