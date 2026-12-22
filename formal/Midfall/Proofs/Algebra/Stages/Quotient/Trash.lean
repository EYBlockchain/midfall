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
* `trash_adds`: **the trash block adds the identities of all trash arguments.**

## Proof strategy
One argument: the constraints and the selector are computed in one scope (`compress_val`, then
`emit_val`); three lines follow, `1 - s`, times the evaluation, and the difference; then the fold
(`foldBlock_adds`). All arguments: one list pairs the evaluations and the arguments of the key with
the planned lines, and `AddsBetween.flatMap` runs over it.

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
open Midfall.Gen (Plan QuotientBlock ProtocolPlan)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Trash
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps} {rd : Reads (Fr r) G}
  {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The plan of the generated bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- **The block of one trash argument adds its identity.**

    In words: for a trash argument `t` of the key, planned as `q` with its evaluation at the address
    `a`, the block adds `trashVal`: the constraints compressed by the trash challenge, minus
    `(1 - s)·ev`, where `s` is the selector's value. It ends with the variables it started with, and
    changes the main accumulator only.

    Hypotheses: `hr`, `hy`: `r` is the modulus and `y` the challenge; `ha`: the word at `a` is the
    evaluation, in every store with the inputs; `hh`: the helpers that the lines call are declared.
    The trash challenge is in the variable `q_trash_tau`, which the block around declares.

    Used by `trash_adds`. -/
theorem trashTerm_adds (S : QSetting C p vk Q D) {V0 : Vars}
    (hr : look V0 "r" = some rW) (hy : look V0 "y" = some (wd rd.y))
    {t : TrashArgument (Fr r)} {a : Nat} {ev : Fr r} {q : QTrash}
    (hq : Midfall.Gen.Quotient.trashTerm vk.cs p.qWords t a = .ok q)
    (ha : ∀ σ, inputs σ → σ (.mem "data" (datIx p a)) = wd ev)
    (hh : ∀ f ∈ Midfall.Gen.Quotient.helpersOf [trashTermPC p.quotientMap.toMainMap q],
      C.F.lookup f.name = some (PFn.sig f).2) :
    AddsBetween Q.cfg numerW inputs (fun _ => True) rd.y (onMain [trashVal vals ev t])
      (· = ("q_trash_tau", wd rd.trash) :: V0) (· = ("q_trash_tau", wd rd.trash) :: V0)
      (semL C env ω (toACodeL [trashTermPC p.quotientMap.toMainMap q])) := by
  -- Strategy: 1. the constraints, then the selector, in one scope; 2. the three lines after them,
  -- each by its shape; the fold by `foldBlock_adds`.
  obtain ⟨es, h1, hq⟩ := bind_ok hq
  obtain ⟨s, h2, hq⟩ := bind_ok hq
  cases hq
  have hr1 : look (("q_trash_tau", wd rd.trash) :: V0) "r" = some rW := by
    simpa [look_cons] using hr
  have hy1 : look (("q_trash_tau", wd rd.trash) :: V0) "y" = some (wd rd.y) := by
    simpa [look_cons] using hy
  have hτ : look (("q_trash_tau", wd rd.trash) :: V0) "q_trash_tau" = some (wd rd.trash) := by
    simp [look_cons]
  generalize ("q_trash_tau", wd rd.trash) :: V0 = V1 at *
  refine (foldBlock_adds (W := fun _ => False) C env ω natP _ "q_trash_eval"
    fun acc σ hi hA => ?_).mono (fun _ h => h.elim False.elim id) (fun _ h => h) (fun _ h => h)
      fun _ h => h
  -- 1. the constraints, then the selector
  obtain ⟨g1, g2⟩ := lowerAll_val S.toQPlanned hi h1 (vals).tau
  obtain ⟨g3, g4⟩ := lowered_val S.toQPlanned hi h2
  have K1 := compress_val (O := ["q_trash_tau"]) (c := (vals).tau) (by decide) true
    (List.mem_singleton_self _) (E0 := valOf V1) (by simp only [valOf, hτ]; rfl)
    (Scope.empty (P := EvalName vk.cs p.qWords.toQLayout)) g2
  have K2 := emit_val (by decide) true K1.scope g4
  obtain ⟨A, e1, e2, e3⟩ := lines_sem C env ω (n := {}) (σ := σ) rfl K2.scope hr1 (fun _ => rfl)
    (HelpersIn.block hh).left.left
  have k1 := (e3 _).trans ((K2.ext _ K1.live).2.trans K1.val)
  have k2 := (e3 _).trans K2.val
  have k3 := live_ne (K2.ext _ K1.live).1 K2.scope (y := "q_trash_one_minus_selector")
    (by decide) (by decide)
  have k4 := live_ne (K2.ext _ K1.live).1 K2.scope (y := "q_trash_scaled") (by decide) (by decide)
  rw [← g1] at k1
  rw [← g3] at k2
  have hr2 := (look_outer e2).trans hr1
  have hy2 := (look_outer e2).trans hy1
  -- 2. the three lines after them
  let u := 1 - exprT vals t.selector
  refine ⟨("q_trash_eval", wd (trashVal vals ev t)) :: ("q_trash_scaled", wd (u * ev)) ::
    ("q_trash_one_minus_selector", wd u) :: A, σ, ?_, ?_, ?_, ?_, hA, fun _ _ => rfl⟩
  · rw [toACodeL_append, List.cons_append, List.cons_append, List.cons_append]
    refine (semL_append_next _ (by exact e1)).trans ?_
    generalize A ++ V1 = V2 at *
    refine .trans (semL_let (v := wd u) _ (val_sub hr2 val_one k2)) ?_
    refine .trans (semL_let (v := wd (u * ev)) _ (val_mul (x := u) (by simpa [look_cons] using hr2)
      (val_var (by simp [look_cons])) (by exact ha σ hi))) ?_
    refine .trans (semL_let _ (val_sub (by simpa [look_cons] using hr2) ?_
      (val_var (by simp [look_cons, u])))) rfl
    exact .trans (by simp [PExpr.toAExpr, AExpr.eval, look_cons, k3.symm, k4.symm, valOf]) k1
  · simpa [look_cons] using hr2
  · simpa [look_cons] using hy2
  · simp [look_cons]

/-- **The trash block adds the identities of the trash arguments**, in order.

    In words: from every state where `r` is the modulus, `y` the challenge, the block's inputs are
    in the store and the accumulators have any values, the generated lines for the trash arguments
    end normally with the same variables, and have added the identities `trashIds`. A circuit
    without a trash argument has no lines.

    Used by `quotient_sem` (`Block.lean`). -/
theorem trash_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg inputs rd.y (onMain (trashIds vals vk.cs))
      (semL C env ω (toACodeL Q.parts.trash)) := by
  -- Strategy: 1. the planned lines, by number; 2. one list `zs` for the identities and for the
  -- code; 3. the load of the challenge, then `AddsBetween.flatMap` over `zs`.
  obtain ⟨n1, n2⟩ := trashIds_eq S.toQPlanned rd lg
  have hn : Q.parts.trash = if D.trash.isEmpty then [] else
      [trashPC p.quotientMap.toMainMap p.quotientMap.tau D.trash] := by rw [S.parts.parts]; rfl
  -- 1. the planner's result for each argument
  have hD := S.parts.trash
  rw [S.cs] at hD
  unfold trashTerms at hD
  dsimp only at hD
  split at hD
  · cases hD
  next hlen =>
  have hlen : p.trashPtrs.length = vk.cs.trashcans.toList.length := not_not.1 hlen
  have hF := mapM_ok hD
  have hl : D.trash.length = vk.cs.trashcans.toList.length := by
    rw [← hF.length_eq]; simp [Plan.qWords, hlen]
  have hv : (vals).trash.toList.length = vk.cs.trashcans.toList.length := by simpa using n1
  -- 2. one list for the identities and for the code
  let zs := ((vals).trash.toList.zip vk.cs.trashcans.toList).zip D.trash
  have z1 : zs.map (·.1) = (vals).trash.toList.zip vk.cs.trashcans.toList :=
    List.map_fst_zip (by rw [List.length_zip]; omega)
  have z2 : zs.map (·.2) = D.trash := List.map_snd_zip (by rw [List.length_zip]; omega)
  have ht : onMain (trashIds vals vk.cs) =
      zs.flatMap fun z => onMain [trashVal vals z.1.1.trashEval z.1.2] := by
    rw [n2, ← z1, onMain, List.map_map, List.map_map, List.map_eq_flatMap]
    rfl
  by_cases h0 : D.trash = []
  · have h1 : zs = [] := by simpa [h0] using z2
    rw [ht, hn, h0, h1]
    exact .nil C env ω
  have h1 : D.trash.isEmpty = false := by simpa using h0
  rw [h1, ite_eq_right (by simp)] at hn
  have hh : HelpersIn C (.letE "q_trash_tau" (.load (pn "TRASH_CHALLENGE_MPTR" p.quotientMap.tau)
      "data" (dataIx p.quotientMap.dataBase p.quotientMap.tau)) ::
        D.trash.map (trashTermPC p.quotientMap.toMainMap)) := by
    have := S.helpersIn.right
    rw [hn] at this
    exact this.block
  have hc : ∀ l : List QTrash, toACodeL (l.map (trashTermPC p.quotientMap.toMainMap)) =
      l.flatMap fun q => toACodeL [trashTermPC p.quotientMap.toMainMap q] := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, ← ih]; rfl
  have hb : toACodeL Q.parts.trash = [.block (toACodeL [.letE "q_trash_tau"
      (.load (pn "TRASH_CHALLENGE_MPTR" p.quotientMap.tau) "data"
        (dataIx p.quotientMap.dataBase p.quotientMap.tau))] ++
        zs.flatMap fun z => toACodeL [trashTermPC p.quotientMap.toMainMap z.2])] := by
    rw [hn, show (zs.flatMap fun z => toACodeL [trashTermPC p.quotientMap.toMainMap z.2]) =
      (zs.map (·.2)).flatMap fun q => toACodeL [trashTermPC p.quotientMap.toMainMap q] by
        rw [List.flatMap_map], z2, ← hc]
    rfl
  -- 3. the block
  rw [hb, ht]
  refine AddsBetween.block (Out := fun _ => True) (W := numerW) C env ω
    (fun k hk => ⟨0, .inl hk⟩) fun V0 hr hy => ?_
  have a := AddsBetween.flatMap (cfg := Q.cfg) (In := inputs) (y := rd.y) (W := numerW)
    (I := (· = ("q_trash_tau", wd rd.trash) :: V0))
    (quotIn_stable' p _ fun i h => by simp [numerW] at h) C env ω
    (fun z => toACodeL [trashTermPC p.quotientMap.toMainMap z.2])
    (fun z => onMain [trashVal vals z.1.1.trashEval z.1.2]) zs fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      have i2 : i < D.trash.length := List.lt_length_right_of_zip hi
      have i1 : i < vk.cs.trashcans.toList.length := hl ▸ i2
      have h2 := (List.forall₂_iff_get.1 hF).2 i (by simpa [Plan.qWords, hlen] using i1) i2
      simp only [List.get_eq_getElem, List.getElem_zip] at h2
      have i3 : i < p.protocol.trash := by
        have h : p.protocol.trash = vk.cs.trashcans.toList.length := by simpa [idInOf] using hv
        rw [h]; exact i1
      have e1 : p.qWords.trash[i]'(hlen ▸ i1) = p.evalAt (.trash 0 i) 0 := by
        simp [Plan.qWords, Plan.trashPtrs]
      have e2 : ((vals).trash.toList[i]'(hv ▸ i1)).trashEval =
          rd.evalNamed p.protocol (.trash 0 i) 0 := by simp [idInOf]
      have e3 : zs[i] = (((vals).trash.toList[i]'(hv ▸ i1), vk.cs.trashcans.toList[i]),
        D.trash[i]) := by simp [zs]
      rw [e3, e2]
      have h3 : trashTerm vk.cs p.qWords vk.cs.trashcans.toList[i] (p.evalAt (.trash 0 i) 0) =
          .ok D.trash[i] := by rw [← e1]; exact h2
      exact trashTerm_adds S hr hy h3 (fun σ hi => evalAt_read hi (List.mem_append_right _
        (List.mem_map.2 ⟨i, List.mem_range.2 i3, rfl⟩)))
        (hh.single (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem i2))))
  intro acc V σ hV hin ha
  subst hV
  obtain ⟨V', σ', e, h4, h5, h6, h7⟩ := a acc _ σ rfl hin ha
  refine ⟨V', σ', ?_, ⟨[_], h4⟩, h5, h6, h7⟩
  exact (semL_append_next _ (semL_let (v := wd rd.trash) [] (by exact hin.trash))).trans e

end Trash

end Midfall.Proofs.Algebra.Stages
