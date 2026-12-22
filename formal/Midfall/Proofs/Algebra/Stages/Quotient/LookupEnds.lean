import Midfall.Proofs.Algebra.Stages.Quotient.LookupInputs

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupEnds: the first and the last identity of a lookup

## Purpose
Around the identities of its chunks a lookup has two more: the running sum is 0 at the first and at
the last row, and it steps from row to row by the helpers' sum minus the multiplicity over the
table's factor. This file proves that their two blocks add them. Layer: algebra (SPEC §10).

## Main definitions
* `lkAccLines`: the lines of the last identity before its fold, with the lines for the sum of the
  helpers as a parameter.

## Main statements
* `sumH_sem`: the lines that add the helpers.
* `lkAccPC_eq`: the block of the last identity is `lkAccLines` and the fold, with or without
  helpers.
* `lkAccLines_sem`: these lines compute the value of the last identity.
* `lkEnds_adds`: **the two blocks add the two identities.**

## Proof strategy
The first block is one product. In the second, the selector and the table are computed in one scope
(`emit_val`, then `compress_val`), and five lines follow; each has one of the shapes of
`val_mul`, `val_add`, `val_sub`. The contract computes `z' - (z + s·Σh)` and puts the factor of the
usable rows in front; the Reference's form is the same by `ring`.

## Assumptions
None.

## Not covered
The chunks' identities: `LookupChunk.lean`. That the evaluations are in the plan's words: `LkRel`,
which `LookupPlan.lean` proves.

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`lkBoundaryPC`, `lkAccPC`);
`proofs/src/plonk/logup.rs:441-477`; Rust `src/lowering/quotient.rs:1583-1590`, `1708-1748` of
`proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Ends
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {F : Folding}
  {vk : VerifyingKey (Fr r) G} {pp : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- What the emitters are given: the addresses, and the way to fold. -/
local notation "natP" => famPlan p F

/-- **The sum of the helpers**: the first is loaded, the others are added one by one. -/
theorem sumH_sem {σ : Store} : ∀ (hs : List EvalWord) (xs : List (Fr r)) (s : Fr r) (V : Vars),
    look V "r" = some rW → hs.map (wordOf p σ) = xs.map wd →
    semL C env ω (toACodeL (hs.map fun h => .assign "q_lookup_sum_h"
      (.op3 .addmod (pv "q_lookup_sum_h") (h.loadPE p.quotientMap.dataBase) (pv "r"))))
      (("q_lookup_sum_h", wd s) :: V) σ = .next (("q_lookup_sum_h", wd (s + xs.sum)) :: V) σ
  | [], xs, s, V, _, h => by
      have : xs = [] := by simpa using h.symm
      simp [this, toACodeL, semL]
  | w :: hs, [], _, _, _, h => by simp at h
  | w :: hs, x :: xs, s, V, hr, h => by
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [List.sum_cons, ← add_assoc]
      refine .trans (semL_step (V' := ("q_lookup_sum_h", wd (s + x)) :: V) _ ?_)
        (sumH_sem hs xs (s + x) V hr h2)
      have h3 := val_add (env := env) (V := ("q_lookup_sum_h", wd s) :: V) (σ := σ)
        (by simpa [look_cons] using hr) (a := pv "q_lookup_sum_h") (x := s)
        (val_var (by simp [look_cons])) (b := w.loadPE p.quotientMap.dataBase) h1
      rw [PCode.toACode, ACode.sem, h3]
      simp [vset]

/-- **The lines of the last identity**, before the fold, with the lines `sl` that add the helpers
    and the expression `sH` of their sum. -/
def lkAccLines (P : NativePlan) (l : LookupPlan) (sl : List PCode) (sH : PExpr) : List PCode :=
  let r := pv "r"
  let d := P.dataBase
  let sel := (l.selector.eval P.pow5).emit {}
  let tab := compress P.pow5 "q_lookup_theta" l.table none sel.2
  sl ++ tab.2.code P ++
    [.letE "q_lookup_s_sum_h" (pmulmod (pv sel.1) sH r),
     .letE "q_lookup_diff" (.op3 .addmod (l.zNext.loadPE d)
       (.op2 .sub r (.op3 .addmod (l.z.loadPE d) (pv "q_lookup_s_sum_h") r)) r),
     .letE "q_lookup_t_beta" (.op3 .addmod (pv tab.1) (pv "q_lookup_beta") r),
     .letE "q_lookup_core" (.op3 .addmod (pmulmod (pv "q_lookup_diff") (pv "q_lookup_t_beta") r)
       (l.m.loadPE d) r),
     .letE "q_lookup_eval" (pmulmod (pv "q_lookup_active") (pv "q_lookup_core") r)]

/-- The last identity's block: without helpers the sum is the literal 0. -/
theorem lkAccPC_eq (P : NativePlan) (l : LookupPlan) : ∃ sl sH,
    lkAccPC P l = .block (lkAccLines P l sl sH ++
      foldPC P ⟨l.first + 1 + (l.chunks.zip l.hs).length, none⟩ "q_lookup_eval") ∧
      ((l.hs = [] ∧ sl = [] ∧ sH = pd 0) ∨ ∃ h hs, l.hs = h :: hs ∧
        sl = (.letE "q_lookup_sum_h" (h.loadPE P.dataBase) :: hs.map fun h' =>
          .assign "q_lookup_sum_h" (.op3 .addmod (pv "q_lookup_sum_h") (h'.loadPE P.dataBase)
            (pv "r"))) ∧ sH = pv "q_lookup_sum_h") := by
  cases h : l.hs with
  | nil => exact ⟨[], pd 0, by simp only [lkAccPC, h]; rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | cons w hs => exact ⟨_, _, by simp only [lkAccPC, h]; rfl, .inr ⟨w, hs, rfl, rfl, rfl⟩⟩

/-- **The lines of the last identity compute its value.**

    In words: let `x` be the sum of the helpers. The lines `sl` come first; they declare no variable
    but `q_lookup_sum_h` (`h2`) and leave `x` in the expression `sH`, which the lines of the
    selector and of the table do not change (`h3`). Then all lines end normally in the same store,
    the value of the identity is in `q_lookup_eval`, and `r` and `y` are still those of the body.

    `hβ`, `hθ`, `hac`: the variables that the body declared first (`lkHead`). `h5`: the store has
    what `q_pow5` reads. -/
theorem lkAccLines_sem (S : QCommon p vk pp ls ts) {V1 : Vars} (hr : look V1 "r" = some rW)
    (hβ : look V1 "q_lookup_beta" = some (wd (vals).beta))
    (hθ : look V1 "q_lookup_theta" = some (wd (vals).theta))
    (hac : look V1 "q_lookup_active" = some (wd (1 - ((vals).lLast + (vals).lBlind))))
    {l : LookupPlan} {la : LogupChunkedArgument (Fr r)} {ev : Logup.Evals (Fr r)} {σ : Store}
    (hi : inputs σ) (h5 : HelpOk F σ) (hl : LkRel p vk.cs l la ev σ) {sl : List PCode}
    {sH : PExpr} {x : Fr r} {B : Vars} (h1 : semL C env ω (toACodeL sl) V1 σ = .next (B ++ V1) σ)
    (h2 : ∀ e ∈ B, e.1 = "q_lookup_sum_h")
    (h3 : ∀ A : Vars, (∀ e ∈ A, isOuter e.1 = false) →
      sH.toAExpr.eval env (A ++ (B ++ V1)) σ = wd x)
    (hh : HelpersIn C (F.pow5PF p.quotientMap.toMainMap) (lkAccLines natP l sl sH)) :
    ∃ A, semL C env ω (toACodeL (lkAccLines natP l sl sH)) V1 σ =
      .next (("q_lookup_eval", wd (((ev.accumulatorNextEval - ev.accumulatorEval -
          exprT vals la.selector * x) * (compT vals (vals).theta la.tableExpressions +
          (vals).beta) + ev.multiplicitiesEval) * (1 - ((vals).lLast + (vals).lBlind)))) ::
        (A ++ V1)) σ ∧ ∀ y ∈ ["r", "y"], look (A ++ V1) y = look V1 y := by
  -- Strategy: 1. the selector and the table, in one scope; 2. the five lines after them, each by
  -- its shape.
  have hB : ∀ y, y ≠ "q_lookup_sum_h" → look (B ++ V1) y = look V1 y := fun y hy =>
    look_append_of_not_mem fun h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact hy (h2 e he)
  obtain ⟨g1, g2⟩ := lowered_val S hi hl.selector
  obtain ⟨g3, g4⟩ := lowerAll_val S hi hl.table (vals).theta
  -- 1. the selector and the table
  have K1 := emit_val (O := ["q_lookup_theta"]) (E0 := valOf (B ++ V1)) (by decide)
    p.quotientMap.pow5 (Scope.empty (P := EvalName vk.cs p.qWords.toQLayout)) g2
  have K2 := compress_val (c := (vals).theta) (by decide) p.quotientMap.pow5
    (List.mem_singleton_self "q_lookup_theta") (by simp [valOf, hB, hθ]) K1.scope g4
  obtain ⟨A, e1, e2, e3⟩ := lines_sem C env ω F p.quotientMap.toMainMap (n := {}) (σ := σ) rfl
    K2.scope ((hB _ (by decide)).trans hr) h5 (fun _ => rfl) hh.left.right
  have hA : ∀ y, isOuter y = true → y ≠ "q_lookup_sum_h" →
      look (A ++ (B ++ V1)) y = look V1 y := fun y h h' => (look_outer e2 h).trans (hB y h')
  have k1 := (e3 _).trans ((K2.ext _ K1.live).2.trans K1.val)
  have k2 := (e3 _).trans K2.val
  have k3 := live_ne K2.live K2.scope (y := "q_lookup_s_sum_h") (by decide) (by decide)
  have k4 := live_ne K2.live K2.scope (y := "q_lookup_diff") (by decide) (by decide)
  rw [← g1] at k1
  rw [← g3] at k2
  have h4 := h3 A e2
  have hr2 := (hA "r" (by decide) (by decide)).trans hr
  have hβ2 := (hA "q_lookup_beta" (by decide) (by decide)).trans hβ
  have hac2 := (hA "q_lookup_active" (by decide) (by decide)).trans hac
  -- 2. the five lines after them
  let s := exprT vals la.selector * x
  let d := ev.accumulatorNextEval - (ev.accumulatorEval + s)
  let t := compT vals (vals).theta la.tableExpressions + (vals).beta
  let c := d * t + ev.multiplicitiesEval
  have hv : ((ev.accumulatorNextEval - ev.accumulatorEval - s) * t + ev.multiplicitiesEval) *
      (1 - ((vals).lLast + (vals).lBlind)) = (1 - ((vals).lLast + (vals).lBlind)) * c := by
    simp only [c, d]; ring
  refine ⟨("q_lookup_core", wd c) :: ("q_lookup_t_beta", wd t) :: ("q_lookup_diff", wd d) ::
    ("q_lookup_s_sum_h", wd s) :: (A ++ B), ?_, fun y hy => ?_⟩
  · rw [lkAccLines, toACodeL_append, toACodeL_append, List.append_assoc, List.cons_append,
      List.cons_append, List.cons_append, List.cons_append, List.append_assoc]
    refine (semL_append_next _ h1).trans ((semL_append_next _ (by exact e1)).trans ?_)
    generalize A ++ (B ++ V1) = V2 at *
    rw [hv]
    have r1 : ∀ {v}, look (("q_lookup_s_sum_h", v) :: V2) "r" = some rW := by
      intro v; simpa [look_cons] using hr2
    have r2 : ∀ {v w}, look (("q_lookup_diff", w) :: ("q_lookup_s_sum_h", v) :: V2) "r" =
      some rW := by intro v w; simpa [look_cons] using hr2
    refine .trans (semL_let (v := wd s) _ (val_mul hr2 k1 h4)) ?_
    refine .trans (semL_let (v := wd d) _ (val_sub r1 (by exact hl.zNext) (val_add r1
      (by exact hl.z) (val_var (by simp [look_cons]))))) ?_
    refine .trans (semL_let (v := wd t) _ (val_add r2 ?_ (val_var ?_))) ?_
    · exact .trans (by simp [PExpr.toAExpr, AExpr.eval, look_cons, k3.symm, k4.symm, valOf]) k2
    · simpa [look_cons] using hβ2
    refine .trans (semL_let (v := wd c) _ (val_add (by simpa [look_cons] using hr2)
      (val_mul (by simpa [look_cons] using hr2) (val_var (by simp [look_cons]))
        (val_var (by simp [look_cons]))) (by exact hl.m))) ?_
    exact .trans (semL_let _ (val_mul (by simpa [look_cons] using hr2)
      (val_var (by simpa [look_cons] using hac2)) (val_var (by simp [look_cons])))) rfl
  · have h5 := hA y (by revert y; decide) (by revert y; decide)
    rw [List.mem_cons, List.mem_singleton] at hy
    rw [← h5]
    rcases hy with rfl | rfl <;> simp [look_cons]

/-- **The first and the last identity of a lookup**, for both ways to fold.

    In words: for a planned lookup `l` that is the lookup `la` of the key, with the evaluations
    `ev`, the first block adds `(l_0 + l_last)·z`; the last one adds
    `((z' - z - s·Σh)·(t + β) + m)·(1 - (l_last + l_blind))`. Here `z`, `z'` are the running sum at
    `x` and at `ωx`, `s` the selector, `Σh` the sum of the helpers that have a chunk, `t` the table
    compressed by `θ`, `m` the multiplicities. The numbers of the two identities are `l.first` and
    `l.first + 1` plus the number of chunks. Both blocks end with the variables they started with
    and change the main accumulator only.

    Hypotheses: `hr`, `hy`: `r` is the modulus, and the fold finds the challenge; `hl`: the plan's
    words hold the evaluations in every store with the inputs; `hn`: there is room for the
    identities; `hh`: the helpers that the last block calls are declared. The first block calls
    none.

    Used by `lookup_adds`. -/
theorem lkEnds_adds (S : QCommon p vk pp ls ts) {V0 : Vars} (hr : look V0 "r" = some rW)
    (hy : FoldScope F rd.y V0) {M : Nat} {l : LookupPlan} {la : LogupChunkedArgument (Fr r)}
    {ev : Logup.Evals (Fr r)} (hl : ∀ σ, inputs σ → LkRel p vk.cs l la ev σ)
    (hn : Fits F (l.first + 1 + (l.chunks.zip l.hs).length + 1))
    (hh : HelpersIn C (F.pow5PF p.quotientMap.toMainMap) [lkAccPC natP l]) :
    let pairs := la.inputExpressionChunks.toList.zip ev.helperEvals.toList
    Folds F rd.y numerW inputs (fun _ => True) l.first
        [((vals).l0 + (vals).lLast) * ev.accumulatorEval]
        (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
        (semL C env ω (toACodeL [lkBoundaryPC natP l])) ∧
      Folds F rd.y numerW inputs (fun _ => True) (l.first + 1 + (l.chunks.zip l.hs).length)
        [((ev.accumulatorNextEval - ev.accumulatorEval -
            exprT vals la.selector * (pairs.map (·.2)).sum) *
          (compT vals (vals).theta la.tableExpressions + (vals).beta) + ev.multiplicitiesEval) *
          (1 - ((vals).lLast + (vals).lBlind))]
        (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
        (semL C env ω (toACodeL [lkAccPC natP l])) := by
  -- Strategy: each block by `foldBlock_adds`. The first is one line. The second is
  -- `lkAccLines_sem`, after the sum of the helpers (`sumH_sem`), for which there is no line without
  -- a helper.
  intro pairs
  obtain ⟨hr1, hy1, hβ, hθ⟩ := look_lkHead (M := M) (a := vals) (P := natP) (V0 := V0)
  rw [hr] at hr1
  replace hy1 := hy.of_look hy1
  have hls : look (lkHead natP M vals ++ V0) "q_lookup_lsum" =
      some (wd ((vals).l0 + (vals).lLast)) := by simp [lkHead, look_cons]
  have hac : look (lkHead natP M vals ++ V0) "q_lookup_active" =
      some (wd (1 - ((vals).lLast + (vals).lBlind))) := by simp [lkHead, look_cons]
  generalize lkHead natP M vals ++ V0 = V1 at *
  constructor
  · refine (foldBlock_adds (W := fun _ => False) (s := ⟨l.first, none⟩) C env ω (natP).toMainMap
      [_] "q_lookup_eval" (fun _ h => h.elim) hr1 hy1 (hn.le (by rw [ix_none]; omega))
      fun σ hi _ => ⟨[("q_lookup_eval",
        wd (((vals).l0 + (vals).lLast) * ev.accumulatorEval))], σ, ?_, ?_, ?_, ?_,
        fun _ _ => rfl⟩).mono (fun _ h => h.elim False.elim id) (fun _ h => h) (fun _ h => h)
        fun _ h => h
    · exact (semL_let _ (val_mul hr1 (val_var hls) (by exact (hl σ hi).z))).trans rfl
    · simp [look_cons]
    · simp [look_cons]
    · simp [look_cons]
  · obtain ⟨sl, sH, e0, h0⟩ := lkAccPC_eq natP l
    rw [e0] at hh ⊢
    refine (foldBlock_adds (W := fun _ => False)
      (s := ⟨l.first + 1 + (l.chunks.zip l.hs).length, none⟩) C env ω (natP).toMainMap _
      "q_lookup_eval" (fun _ h => h.elim) hr1 hy1 hn fun σ hi h5 => ?_).mono
        (fun _ h => h.elim False.elim id) (fun _ h => h) (fun _ h => h) fun _ h => h
    have hL := hl σ hi
    -- the sum of the helpers is the Reference's
    have hsz : la.inputExpressionChunks.toList.length = l.chunks.length :=
      (mapM_ok hL.chunks).length_eq
    have hsz' : ev.helperEvals.toList.length = l.hs.length := by
      simpa using (congrArg List.length hL.hs).symm
    have hp : pairs.map (·.2) = ev.helperEvals.toList :=
      List.map_snd_zip (by rw [hsz, hsz', hL.size])
    have hs : ∃ B : Vars, semL C env ω (toACodeL sl) V1 σ = .next (B ++ V1) σ ∧
        (∀ e ∈ B, e.1 = "q_lookup_sum_h") ∧ ∀ A : Vars, (∀ e ∈ A, isOuter e.1 = false) →
          sH.toAExpr.eval env (A ++ (B ++ V1)) σ = wd (pairs.map (·.2)).sum := by
      have h3 := hL.hs
      rw [hp]
      rcases h0 with ⟨h0, rfl, rfl⟩ | ⟨w, hs, h0, rfl, rfl⟩ <;> rw [h0] at h3
      · refine ⟨[], rfl, by simp, fun A _ => ?_⟩
        rw [show ev.helperEvals.toList = [] by simpa using h3.symm, List.sum_nil]
        exact val_zero
      · obtain ⟨x, xs, h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3.symm
        rw [h4, List.sum_cons]
        refine ⟨[("q_lookup_sum_h", wd (x + xs.sum))], ?_, by simp, fun A hA => ?_⟩
        · exact (semL_let (v := wd x) _ (by exact h5.symm)).trans (sumH_sem hs xs x V1 hr1 h6.symm)
        · exact val_var ((look_outer hA).trans (by simp [look_cons]))
    obtain ⟨B, h1, h2, h3⟩ := hs
    obtain ⟨A, e1, e2⟩ := lkAccLines_sem S hr1 hβ hθ hac hi h5 hL h1 h2 h3
      (HelpersIn.block hh).left
    refine ⟨_ :: A, σ, e1, ?_, ?_, ?_, fun _ _ => rfl⟩
    · simpa [look_cons] using e2 "r" (by decide)
    · simpa [look_cons] using e2 "y" (by decide)
    · simp [look_cons]

end Ends

end Midfall.Proofs.Algebra.Stages
