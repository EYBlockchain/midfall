import Midfall.Proofs.Algebra.Stages.Quotient.Families
import Midfall.Proofs.Algebra.Stages.Quotient.Finish
import Midfall.Proofs.Algebra.Stages.Quotient.Gates
import Midfall.Proofs.Algebra.Stages.Quotient.Prologue

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Block: the quotient block computes `quotientT` (W4)

## Purpose
Puts the parts of the quotient block together: the prologue, the gates in generated code, the
interpreter's loop with the two native bodies, the trash arguments, and the end. The result is the
statement of the section, `quotient_refines`. Layer: algebra (SPEC §10), part 1.

## Main statements
* `permBody_adds`, `lookups_adds`, `trash_adds`: the bodies of the three families add their
  identities to the accumulators of the block.
* `quotient_sem`: the block, for given inputs.
* `quotient_refines`: **the block computes `quotientT`.**

## Proof strategy
Every part "adds" a list of identities to the accumulators (`AddsTerms`), and two parts in sequence
add the two lists one after the other. So the block adds all identities, in the compiler's order;
the compiler's theorem `program_closed` says that the accumulators then hold the batched sums, with
the powers of `y` that `quotientT` has. The bodies of the three families are proved for both ways
to add up identities; here the fold is `A := A · y + v` (`FoldsPiece.onAccs`).

    planner facts     evalWords_of_quotIn                                (GatesWords)
    prologue          prologue_sem                                       (Prologue)
    generated gates   ident_adds -> inline_adds, native_adds             (Gates)
    bytecode          loop_adds                                          (QuotientGates)
    permutation       permBody_folds                (Families)           => permBody_adds
    lookups           lookupBody_folds              (Families)           => lookups_adds
    trash             trashBody_folds               (Trash)              => trash_adds
    end               finish_sem                                         (Finish)
    all                                                                  => quotient_refines

## Assumptions
None: the setting `QSetting` holds for every plan of a successful `gen` (`QuotientOf.refines`).

## Not covered
That `quotientT` is what the Reference computes: `Stages/QuotientV/`.

## References
`docs/STAGES.md` §2; templates
`partials/verifier/QuotientAndLinearization.yul`,
`partials/quotient_numerator/QuotientNumeratorBlock.yul`; `Midfall/Ir/Blocks/Quotient/Block.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Ctx Oracle Store Slot Vars ACode PCode PFn semL look toACodeL)
open Midfall.Ir.Qvm (PermPlan quotientBlockPC qRegsPC qVmRegsPC qBucketsPC qPowersPC qLoopPC
  qEpiloguePC qFinishPC permBodyPC lookupBodyPC trashPC)
open Midfall.Gen (Plan ThetaSlot QuotientBlock)
open Midfall.Gen.Quotient (Target Form selectorCols)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Quotient (Accs Item onMain foldAll_append foldAll_split program_closed)

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block, in the store. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The addresses for the native bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- **The permutation's body adds the permutation's identities** to the accumulators of the block.
    This is `permBody_folds` for the fold `A := A · y + v`; without a column the planner prints no
    body. -/
theorem permBody_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg inputs rd.y (onMain (permIds vals vk.cs vk.csDegree frDelta))
      (semL C env ω (toACodeL (Q.parts.native .perm))) := by
  have hn : Q.parts.native .perm = permBodyPC natP D.perm := by
    rw [S.parts.parts]
    change (if D.perm.vals.isEmpty then [] else permBodyPC natP D.perm) = _
    split
    · next hv =>
      have hz := permSizes (rd := rd) (lg := lg) S.common
      have h3 := hz.sets
      have h4 := hz.pos
      rw [show D.perm.n = 0 by simpa [PermPlan.n] using hv, Nat.zero_add,
        Nat.div_eq_of_lt (by omega)] at h3
      simp [permBodyPC, h3]
    · rfl
  rw [hn]
  exact (permBody_folds (F := .horner) (a := D.perm.first) S.common trivial).onAccs

/-- **The lookups' body adds the lookups' identities** to the accumulators of the block. This is
    `lookupBody_folds` for the fold `A := A · y + v`. -/
theorem lookups_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg inputs rd.y (onMain (lookupIds vals vk.cs vk.csDegree))
      (semL C env ω (toACodeL (Q.parts.native .lookup))) := by
  have hn : Q.parts.native .lookup = lookupBodyPC natP D.lookups := by rw [S.parts.parts]; rfl
  have hh := (S.helpersIn).left.left.right
  rw [hn] at hh ⊢
  exact (lookupBody_folds (F := .horner) (a := 0) S.common (List.forall₂_same.2 fun _ _ => rfl)
    (.of_all (fun _ _ => trivial) _ _) trivial hh).onAccs

/-- **The trash block adds the identities of the trash arguments** to the accumulators of the block.
    This is `trashBody_folds` for the fold `A := A · y + v`; a circuit without a trash argument has
    no lines. -/
theorem trash_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg inputs rd.y (onMain (trashIds vals vk.cs))
      (semL C env ω (toACodeL Q.parts.trash)) := by
  have hn : Q.parts.trash = if D.trash.isEmpty then [] else
      [trashPC (natP).toMainMap .horner p.quotientMap.tau D.trash] := by rw [S.parts.parts]; rfl
  have hh := S.helpersIn.right
  rw [hn] at hh ⊢
  by_cases h0 : D.trash.isEmpty
  · obtain ⟨n1, n2⟩ := trashIds_eq S.common rd lg
    have h1 : D.trash.length = vk.cs.trashcans.toList.length := trash_length S.common
    have h2 : vk.cs.trashcans.toList = [] := by
      rw [← List.length_eq_zero_iff, ← h1]; simpa using h0
    rw [ite_eq_left h0, n2, h2]
    simpa [onMain, toACodeL] using AddsTerms.nil C env ω
  · rw [ite_eq_right h0] at hh ⊢
    exact (trashBody_folds (F := .horner) (a := 0) S.common (List.forall₂_same.2 fun _ _ => rfl)
      (.of_all (fun _ _ => trivial) _ _) trivial hh).onAccs

/-- **The block, for given inputs** `rd` and `lg`: see `quotient_refines`.  -/
theorem quotient_sem (S : QSetting C p vk Q D) {V : Vars}
    {σ : Store} (hV : Flags V) (hi : inputs σ) :
    ∃ σ', semL C env ω [(quotientBlockPC Q.cfg Q.prog Q.parts).toACode] V σ = .next V σ' ∧
      RepQuot p (quotientT p vk frDelta rd lg) σ' ∧ ∀ k, ¬ quotW p k → σ' k = σ k := by
  have hf := quotFacts S.toQPlanned
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  obtain ⟨c₁, c₂, c₃⟩ := counts_eq S.common K.count
  -- the block in five parts
  have hb : (quotientBlockPC Q.cfg Q.prog Q.parts).toACode =
      .block (toACodeL (qRegsPC Q.cfg (qLen Q) ++ qBucketsPC Q.cfg (qLen Q) ++
          qPowersPC Q.cfg (qLen Q)) ++ (toACodeL Q.parts.inline ++
        (toACodeL (qVmRegsPC Q.cfg (qLen Q) ++
          [qLoopPC Q.cfg Q.prog fun k => (Q.parts.native k).map .flush] ++ qEpiloguePC) ++
        (toACodeL Q.parts.trash ++
          toACodeL (qFinishPC Q.cfg (qLen Q) Q.parts.tails Q.parts.quotEval))))) := by
    simp [quotientBlockPC, PCode.toACode, Midfall.Ir.Qvm.qProloguePC,
      Midfall.Ir.Qvm.qSuffixPC, Midfall.Ir.toACodeL_append, Midfall.Ir.Qvm.toACodeL_prePC,
      toACodeL_flush, toACodeL, List.append_assoc]
  -- the prologue
  obtain ⟨σ₁, e₁, a₁, f₁⟩ := prologue_sem (C := C) (env := env) (ω := ω) S hV.2 hi
  have i₁ := quotIn_stable_body p _ σ σ₁ f₁ hi
  have hr : look (regVars Q.cfg (wd rd.y) V) "r" = some rW := by
    simpa [regVars, Midfall.Ir.look_cons] using hV.2
  have hy : look (regVars Q.cfg (wd rd.y) V) "y" = some (wd rd.y) := by
    simp [regVars, Midfall.Ir.look_cons]
  -- the inline gates, the loop, the trash arguments
  have hst := quotIn_stable p (rd, lg)
  have b₁ := (inline_adds (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S).at hr hy
  have b₂ := loop_adds (env := env) (ω := ω) S hst
    (fun _ h => evalWords_of_quotIn S.common S.dataAt h) K.count c₁ c₂ (native_adds S)
    (permBody_adds S) (lookups_adds S) hV.2
  have b₃ := (trash_adds (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S).inner V
  obtain ⟨V₂, σ₂, e₂, ⟨h₂, -, a₂⟩, f₂⟩ :=
    b₁.append (b₂.append b₃ hst fun _ h _ => h) hst (fun _ h _ => h) _ _ σ₁ rfl i₁ a₁
  -- the end
  obtain ⟨V₃, σ₃, e₃, ⟨A, rfl⟩, h₃, h₄, f₃⟩ := finish_sem (C := C) (env := env) (ω := ω) S h₂ a₂
  -- the accumulators are the batched sums
  let vs := (gateIdsT vals vk.cs).map (·.2)
  let ws := permIds vals vk.cs vk.csDegree frDelta ++ lookupIds vals vk.cs vk.csDegree ++
    trashIds vals vk.cs
  have ht : (gateIdsT vals vk.cs).map (·.1) = D.program.gates.map (·.target) := gate_targets K.gate
  have hacc : Accs.zero.foldAll rd.y ((gateItems vals vk.cs D.program).take
      (D.forms.count .inline) ++ ((gateItems vals vk.cs D.program).drop (D.forms.count .inline) ++
        onMain (permIds vals vk.cs vk.csDegree frDelta) ++
        onMain (lookupIds vals vk.cs vk.csDegree) ++ onMain (trashIds vals vk.cs))) =
      Accs.zero.foldAll rd.y (D.program.items vs ++ onMain ws) := by
    rw [← foldAll_split, ← foldAll_append, ← foldAll_append]
    simp only [List.append_assoc]; rfl
  obtain ⟨g₁, g₂⟩ := program_closed K rd.y (vs := vs) (ws := ws)
    (by simpa [vs] using congrArg List.length ht)
    (by simp only [ws, List.length_append, c₁, c₂, c₃]; rfl)
  have hids : (D.program.gates.map (·.target)).zip vs ++ ws.map (fun w => (Target.main, w)) =
      identsT vals vk.cs vk.csDegree frDelta := by
    rw [← ht]
    simp only [vs, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]; rfl
  rw [hids] at g₁ g₂
  refine ⟨σ₃, ?_, ⟨?_, fun s h => ?_⟩, fun k hk => ?_⟩
  · rw [hb, semL_single, ACode.sem, semL_seqM, seqM, e₁]
    simp only [semL_seqM] at e₂ ⊢
    have e₄ : seqM (semL C env ω (toACodeL Q.parts.inline))
        (seqM (semL C env ω (toACodeL (qVmRegsPC Q.cfg (qLen Q) ++
            [qLoopPC Q.cfg Q.prog fun k => (Q.parts.native k).map .flush] ++ qEpiloguePC)))
          (seqM (semL C env ω (toACodeL Q.parts.trash)) (semL C env ω (toACodeL
            (qFinishPC Q.cfg (qLen Q) Q.parts.tails Q.parts.quotEval)))))
        (regVars Q.cfg (wd rd.y) V) σ₁ = .next (A ++ V) σ₃ := by
      rw [← e₃]
      revert e₂
      simp only [seqM]
      generalize semL C env ω (toACodeL Q.parts.inline) (regVars Q.cfg (wd rd.y) V) σ₁ = R₁
      cases R₁ with
      | next V' σ' =>
          dsimp only
          generalize semL C env ω (toACodeL (qVmRegsPC Q.cfg (qLen Q) ++
            [qLoopPC Q.cfg Q.prog fun k => (Q.parts.native k).map .flush] ++ qEpiloguePC)) V' σ' =
            R₂
          cases R₂ with
          | next V'' σ'' =>
              dsimp only
              intro e
              rw [e]
          | _ => intro e; cases e
      | _ => intro e; cases e
    rw [show (_ : Midfall.Ir.Res) = _ from e₄, blockRes_next]
    simp [Midfall.Ir.restoreV]
  · rw [h₃]
    exact congrArg (fun x => wd (-x)) ((congrArg Accs.main hacc).trans g₁)
  · have hs : s < Q.cfg.nsel := hf.nsel ▸ h
    have hs' : s < (selectorCols vk.cs).length := hf.cols ▸ h
    have hs2 : s < D.program.tails.length := hf.tails ▸ hs
    rw [h₄ s hs, hacc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2, Option.getD_some,
      g₂ s _ (List.getElem?_eq_getElem hs2)]
    simp [quotientT, quotOf, hs']
  · have hk' : ¬ bodyW k := fun h => hk (.inl h)
    exact (f₃ k hk).trans ((f₂ k (by
      rintro (h | h | h) <;> exact hk' (.inl h))).trans (f₁ k hk'))

/-- **W4: the quotient block computes `quotientT`.**

    In words: let the planner give the plan `p` and, for it, the quotient's plan `Q`; let the
    planned program be well-formed (`Qvm.wf`; `wf_of_plan`), and the block's helpers be in the table
    of functions. Then from every state in which `success` is 1, `r` is the modulus and the block's
    inputs are in memory (`QuotIn`), the block ends normally with the same variables;
    `QUOTIENT_EVAL_MPTR` and the buckets hold the two components of `quotientT` (`RepQuot`); and it
    has written the slots `quotW` only.

    It never rejects, whatever the evaluations and challenges are. No exclusion enters.

    Strategy: `quotient_sem`, for each pair of inputs. -/
theorem quotient_refines (S : QSetting C p vk Q D) :
    RefinesIn (quotW p) (QuotIn p) (RepQuot p) (fun a => some (quotientT p vk frDelta a.1 a.2))
      (semL C env ω [(quotientBlockPC Q.cfg Q.prog Q.parts).toACode]) :=
  fun _ _ _ hV hi => RunsTo.same (quotient_sem S hV hi)

end

end Midfall.Proofs.Algebra.Stages
