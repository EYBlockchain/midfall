import Midfall.Proofs.Algebra.Stages.Quotient.LookupPlan
import Midfall.Proofs.Algebra.Stages.Quotient.LookupRules

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Trash: the trash arguments

## Purpose
A trash argument compresses its constraints by a challenge of its own and subtracts the evaluation
of the trash polynomial where the selector is not 1. This file proves that the trash block adds
these identities. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `trashTerm_adds`: **the block of one trash argument adds its identity.**
* `trashBody_folds`: **the trash block adds the identities of all trash arguments.**

## Proof strategy
One argument: the constraints and the selector are computed in one scope (`compress_val`, then
`emit_val`); three lines follow, `1 - s`, times the evaluation, and the difference; then the fold
(`foldBlock_adds`). All arguments: one list pairs the evaluations and the arguments of the key with
the planned lines, and `Adds.flatMap` runs over it.

## Assumptions
None.

## Not covered
That `trashVal` is the Reference's value: `trashIds_eq` (`Stages/QuotientEval.lean`).

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean` (`trashPC`); `proofs/src/plonk/trash.rs:58-89`; Rust
`src/lowering/quotient.rs:1762-1801` of `proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan ProtocolPlan)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Trash
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {F : Folding}
  {vk : VerifyingKey (Fr r) G} {pp : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The addresses. -/
local notation "mapM" => NativePlan.toMainMap (QuotientMap.toNativePlan (Plan.quotientMap p))

/-- The definition of `q_pow5` that belongs to the way to fold. -/
local notation "q5" => F.pow5PF mapM

/-- **The block of one trash argument adds its identity**, for both ways to fold.

    In words: for a trash argument `t` of the key, planned as `q` with its evaluation at the address
    `a`, the block adds `trashVal`: the constraints compressed by the trash challenge, minus
    `(1 - s)·ev`, where `s` is the selector's value, as identity number `n`. It ends with the
    variables it started with, and changes the main accumulator only.

    Hypotheses: `hr`, `hy`: `r` is the modulus, and the fold finds the challenge; `ha`: the word at
    `a` is the evaluation, in every store with the inputs; `hn`: there is room for identity `n`;
    `hh`: the helpers that the lines call are declared. The trash challenge is in the variable
    `q_trash_tau`, which the block around declares.

    Used by `trashBody_folds`. -/
theorem trashTerm_adds (S : QCommon p vk pp ls ts) {V0 : Vars}
    (hr : look V0 "r" = some rW) (hy : FoldScope F rd.y V0)
    {t : TrashArgument (Fr r)} {a : Nat} {ev : Fr r} {q : QTrash}
    (hq : Midfall.Gen.Quotient.trashTerm vk.cs p.qWords t a = .ok q)
    (ha : ∀ σ, inputs σ → σ (.mem .data (datIx p a)) = wd ev)
    {n : Nat} (hn : Fits F (n + 1))
    (hh : HelpersIn C q5 [trashTermPC mapM F { q with first := n }]) :
    Folds F rd.y numerW inputs (fun _ => True) n [trashVal vals ev t]
      (· = ("q_trash_tau", wd rd.trash) :: V0) (· = ("q_trash_tau", wd rd.trash) :: V0)
      (semL C env ω (toACodeL [trashTermPC mapM F { q with first := n }])) := by
  -- Strategy: 1. the constraints, then the selector, in one scope; 2. the three lines after them,
  -- each by its shape; the fold by `foldBlock_adds`.
  obtain ⟨es, h1, hq⟩ := bind_ok hq
  obtain ⟨s, h2, hq⟩ := bind_ok hq
  cases hq
  have hr1 : look (("q_trash_tau", wd rd.trash) :: V0) "r" = some rW := by
    simpa [look_cons] using hr
  have hy1 : FoldScope F rd.y (("q_trash_tau", wd rd.trash) :: V0) :=
    hy.of_look (by simp [look_cons])
  have hτ : look (("q_trash_tau", wd rd.trash) :: V0) "q_trash_tau" = some (wd rd.trash) := by
    simp [look_cons]
  generalize ("q_trash_tau", wd rd.trash) :: V0 = V1 at *
  refine (foldBlock_adds (W := fun _ => False) (s := ⟨n, none⟩) C env ω mapM _ "q_trash_eval"
    (fun _ h => h.elim) hr1 hy1 hn fun σ hi h5 => ?_).mono (fun _ h => h.elim False.elim id)
      (fun _ h => h) (fun _ h => h) fun _ h => h
  -- 1. the constraints, then the selector
  obtain ⟨g1, g2⟩ := lowerAll_val S hi h1 (vals).tau
  obtain ⟨g3, g4⟩ := lowered_val S hi h2
  have K1 := compress_val (O := ["q_trash_tau"]) (c := (vals).tau) (by decide) true
    (List.mem_singleton_self _) (E0 := valOf V1) (by simp only [valOf, hτ]; rfl)
    (Scope.empty (P := EvalName vk.cs p.qWords.toQLayout)) g2
  have K2 := emit_val (by decide) true K1.scope g4
  obtain ⟨A, e1, e2, e3⟩ := lines_sem C env ω F mapM (n := {}) (σ := σ) rfl K2.scope hr1 h5
    (fun _ => rfl) (HelpersIn.block hh).left.left
  have k1 := (e3 _).trans ((K2.ext _ K1.live).2.trans K1.val)
  have k2 := (e3 _).trans K2.val
  have k3 := live_ne (K2.ext _ K1.live).1 K2.scope (y := "q_trash_one_minus_selector")
    (by decide) (by decide)
  have k4 := live_ne (K2.ext _ K1.live).1 K2.scope (y := "q_trash_scaled") (by decide) (by decide)
  rw [← g1] at k1
  rw [← g3] at k2
  have hr2 := (look_outer e2).trans hr1
  -- 2. the three lines after them
  let u := 1 - exprT vals t.selector
  refine ⟨("q_trash_eval", wd (trashVal vals ev t)) :: ("q_trash_scaled", wd (u * ev)) ::
    ("q_trash_one_minus_selector", wd u) :: A, σ, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [toACodeL_append, List.cons_append, List.cons_append, List.cons_append]
    refine (semL_append_next _ (by exact e1)).trans ?_
    generalize A ++ V1 = V2 at *
    refine .trans (semL_let (v := wd u) _ (val_sub hr2 val_one k2)) ?_
    refine .trans (semL_let (v := wd (u * ev)) _ (val_mul (x := u) (by simpa [look_cons] using hr2)
      (val_var (by simp [look_cons])) (by exact ha σ hi))) ?_
    refine .trans (semL_let _ (val_sub (by simpa [look_cons] using hr2) ?_
      (val_var (by simp [look_cons, u])))) rfl
    exact .trans (by simp [PExpr.toAExpr, AExpr.eval, look_cons, k3.symm, k4.symm, valOf]) k1
  · simpa [look_cons] using look_outer (x := "r") e2
  · simpa [look_cons] using look_outer (x := "y") e2
  · simp [look_cons]

/-- **Every trash argument has its planned lines.** Used by `trash_adds` (`Block.lean`). -/
theorem trash_length (S : QCommon p vk pp ls ts) : ts.length = vk.cs.trashcans.toList.length := by
  have hD := S.trash
  unfold trashTerms at hD
  dsimp only at hD
  split at hD
  · cases hD
  next hlen =>
  have hlen : p.trashPtrs.length = vk.cs.trashcans.toList.length := not_not.1 hlen
  rw [← (mapM_ok hD).length_eq]
  simp [Plan.qWords, hlen]

/-- **The trash block adds the identities of the trash arguments**, in order, for both ways to fold.

    In words: let `ts'` be the planned trash arguments `ts`, with the numbers of their identities
    from `a` on. From variables in which `r` is the modulus and the fold finds the challenge, and a
    store with the block's inputs and any main sum, the generated lines for `ts'` end normally with
    the same variables, and have added the identities `trashIds`, as numbers `a`, `a + 1`, ….

    Hypotheses: `hts`: `ts'` are the planned ones but for the numbers; `hnum`: the numbers; `hn`:
    there is room; `hh`: the helpers that the lines call are declared.

    Used by `trash_adds` (`Block.lean`) and in `Weighted.lean`. -/
theorem trashBody_folds (S : QCommon p vk pp ls ts) {a : Nat} {ts' : List QTrash}
    (hts : List.Forall₂ (fun t' t => t' = { t with first := t'.first }) ts' ts)
    (hnum : Numbered (fun t => NumAt F t.first) (fun _ => 1) a ts')
    (hn : Fits F (a + (trashIds vals vk.cs).length))
    (hh : HelpersIn C q5 [trashPC mapM F p.quotientMap.tau ts']) :
    FoldsPiece F rd.y inputs a (trashIds vals vk.cs)
      (semL C env ω (toACodeL [trashPC mapM F p.quotientMap.tau ts'])) := by
  -- Strategy: 1. the planned lines, by number; 2. one list `zs` for the identities and for the
  -- code; 3. the load of the challenge, then `Adds.flatMap` over `zs`.
  obtain ⟨n1, n2⟩ := trashIds_eq S rd lg
  -- 1. the planner's result for each argument
  have hD := S.trash
  unfold trashTerms at hD
  dsimp only at hD
  split at hD
  · cases hD
  next hlen =>
  have hlen : p.trashPtrs.length = vk.cs.trashcans.toList.length := not_not.1 hlen
  have hF := mapM_ok hD
  have hl := trash_length S
  have hl' : ts'.length = ts.length := hts.length_eq
  have hv : (vals).trash.toList.length = vk.cs.trashcans.toList.length := by simpa using n1
  -- 2. one list for the identities and for the code
  let zs := ((vals).trash.toList.zip vk.cs.trashcans.toList).zip ts'
  have z1 : zs.map (·.1) = (vals).trash.toList.zip vk.cs.trashcans.toList :=
    List.map_fst_zip (by rw [List.length_zip]; omega)
  have z2 : zs.map (·.2) = ts' := List.map_snd_zip (by rw [List.length_zip]; omega)
  have ht : trashIds vals vk.cs = zs.flatMap fun z => [trashVal vals z.1.1.trashEval z.1.2] := by
    rw [n2, ← z1, List.map_map, List.map_eq_flatMap]
    rfl
  have hc : ∀ l : List QTrash, toACodeL (l.map (trashTermPC mapM F)) =
      l.flatMap fun q => toACodeL [trashTermPC mapM F q] := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ← ih]; rfl
  have hb : toACodeL [trashPC mapM F p.quotientMap.tau ts'] = [.block (toACodeL
      [.letE "q_trash_tau" (.load (pn "TRASH_CHALLENGE_MPTR" p.quotientMap.tau) .data
        (dataIx p.quotientMap.dataBase p.quotientMap.tau))] ++
        zs.flatMap fun z => toACodeL [trashTermPC mapM F z.2])] := by
    rw [show (zs.flatMap fun z => toACodeL [trashTermPC mapM F z.2]) =
      (zs.map (·.2)).flatMap fun q => toACodeL [trashTermPC mapM F q] by
        rw [List.flatMap_map], z2, ← hc]
    rfl
  replace hh := HelpersIn.block hh
  -- 3. the block
  rw [ht] at hn
  rw [hb, ht]
  rw [← z2] at hnum
  refine Adds.block (Out := fun _ => True) (W := numerW) C env ω (fun k hk => .inl hk)
    fun V0 hr hy => ?_
  have a := Adds.flatMap (step := fun x v : Fr r => x * rd.y + v) (rep := SumAt F rd.y)
    (In := inputs) (W := numerW) (I := (· = ("q_trash_tau", wd rd.trash) :: V0))
    (quotIn_stable' p _ fun i h => by simp [numerW] at h) C env ω
    (fun z => toACodeL [trashTermPC mapM F z.2])
    (fun z => [trashVal vals z.1.1.trashEval z.1.2]) zs a <| (Numbered.of_map hnum).imp
      (N := a + zs.length) (by simp) (fun _ _ => rfl) fun z hz n hN hk => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have i3 : i < ts'.length := List.lt_length_right_of_zip hi
      have i2 : i < ts.length := hl' ▸ i3
      have i1 : i < vk.cs.trashcans.toList.length := hl ▸ i2
      have h2 := (List.forall₂_iff_get.1 hF).2 i (by simpa [Plan.qWords, hlen] using i1) i2
      simp only [List.get_eq_getElem, List.getElem_zip] at h2
      have i4 : i < p.protocol.trash := by
        have h : p.protocol.trash = vk.cs.trashcans.toList.length := by simpa [idInOf] using hv
        rw [h]; exact i1
      have e1 : p.qWords.trash[i]'(hlen ▸ i1) = p.evalAt (.trash 0 i) 0 := by
        simp [Plan.qWords, Plan.trashPtrs]
      have e2 : ((vals).trash.toList[i]'(hv ▸ i1)).trashEval =
          rd.evalNamed p.protocol (.trash 0 i) 0 := by simp [idInOf]
      have e3 : zs[i] = (((vals).trash.toList[i]'(hv ▸ i1), vk.cs.trashcans.toList[i]),
        ts'[i]) := by simp [zs]
      have e4 : ts'[i] = { ts[i] with first := ts'[i].first } :=
        (List.forall₂_iff_get.1 hts).2 i i3 i2
      rw [e3] at hk ⊢
      rw [e2]
      have h3 : trashTerm vk.cs p.qWords vk.cs.trashcans.toList[i] (p.evalAt (.trash 0 i) 0) =
          .ok ts[i] := by rw [← e1]; exact h2
      have h4 := hh.single (List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := trashTermPC mapM F) (List.getElem_mem i3)))
      dsimp only at hk ⊢
      rw [e4] at h4 ⊢
      exact Folds.at (trashTerm_adds S hr hy h3 (fun σ hi => evalAt_read hi (List.mem_append_right _
        (List.mem_map.2 ⟨i, List.mem_range.2 i4, rfl⟩))) ((hn.le (by simpa using hN)).at hk)
          h4) hk
  intro x V σ hV hin ha
  subst hV
  obtain ⟨V', σ', e, ⟨h4, h5, h6⟩, h7⟩ := a x _ σ rfl hin ha
  refine ⟨V', σ', ?_, ⟨⟨[_], h4⟩, h5, h6⟩, h7⟩
  exact (semL_append_next _ (semL_let (v := wd rd.trash) [] (by exact hin.trash))).trans e

end Trash

end Midfall.Proofs.Algebra.Stages
