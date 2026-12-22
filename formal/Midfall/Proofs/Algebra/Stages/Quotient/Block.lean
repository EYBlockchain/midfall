import Midfall.Proofs.Algebra.Stages.Quotient.Finish
import Midfall.Proofs.Algebra.Stages.Quotient.Gates
import Midfall.Proofs.Algebra.Stages.Quotient.GatesWords
import Midfall.Proofs.Algebra.Stages.Quotient.Lookup
import Midfall.Proofs.Algebra.Stages.Quotient.LookupPlan
import Midfall.Proofs.Algebra.Stages.Quotient.PermLoops
import Midfall.Proofs.Algebra.Stages.Quotient.PermRef
import Midfall.Proofs.Algebra.Stages.Quotient.PermSets
import Midfall.Proofs.Algebra.Stages.Quotient.PermTables
import Midfall.Proofs.Algebra.Stages.Quotient.Prologue
import Midfall.Proofs.Algebra.Stages.Quotient.Trash

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Block: the quotient block computes `quotientT` (W4)

## Purpose
Puts the parts of the quotient block together: the prologue, the gates in generated code, the
interpreter's loop with the two native bodies, the trash arguments, and the end. The result is the
statement of the section, `quotient_refines`. Layer: algebra (SPEC §10), part 1.

## Main statements
* `permBody_adds`, `lookups_adds`: the two native bodies add the permutation's and the lookups'
  identities.
* `counts_eq`: the three families have as many identities as the compiler counted.
* `quotient_sem`: the block, for given inputs.
* `quotient_refines`: **the block computes `quotientT`.**

## Proof strategy
Every part "adds" a list of identities to the accumulators (`AddsTerms`), and two parts in sequence
add the two lists one after the other. So the block adds all identities, in the compiler's order;
the compiler's theorem `program_closed` says that the accumulators then hold the batched sums, with
the powers of `y` that `quotientT` has.

    planner facts     evalWords_of_quotIn                                (GatesWords)
    prologue          prologue_sem                                       (Prologue)
    generated gates   ident_adds -> inline_adds, native_adds             (Gates)
    bytecode          loop_adds                                          (QuotientGates)
    permutation       permTables_sem, permBoundary_adds, permLinks_adds, permSets_adds
                                                                         => permBody_adds
    lookups           lkRels, lookup_adds                                => lookups_adds
    trash             trash_adds                                         (Trash)
    end               finish_sem                                         (Finish)
    all                                                                  => quotient_refines

## Assumptions
None: the setting `QSetting` holds for every plan of a successful `gen` (`TypedFacts.setting`).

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
open Midfall.Ir.Qvm (EvalWord NExpr QIdent QTrash PermPlan LookupPlan NK identPC quotientBlockPC
  qRegsPC qVmRegsPC qBucketsPC qPowersPC qLoopPC qEpiloguePC qFinishPC permHeadPC permTablesPC
  permBoundaryPC permContPC permSetsPC lookupHeadPC lkBoundaryPC lkChunkPC lkAccPC lookupPC
  inputsPC productsPC maxParallel trashTermPC trashPC)
open Midfall.Gen (Plan ThetaSlot QuotientBlock)
open Midfall.Gen.Quotient (Target Form selectorCols lowerN lowerAll gateIdent boundIdent
  countsOf)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Quotient (EvalWords InMap Places Accs Item onMain nativeItems foldAll_append
  foldAll_split program_closed)

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block, in the store. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- The addresses for the native bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- The slots of the permutation's body are among those of a piece. -/
private theorem permW {n : Nat} (k : Slot) :
    stackPW n k ∨ numerW k → pieceW k := by
  rintro (⟨i, hi, rfl⟩ | h')
  · exact ⟨i, .inr (.inr rfl)⟩
  · exact ⟨0, .inl h'⟩

/-- **The permutation's body adds the permutation's identities.**  -/
theorem permBody_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg inputs rd.y (onMain (permIds vals vk.cs vk.csDegree frDelta))
      (semL C env ω (toACodeL (Q.parts.native .perm))) := by
  have hz := permSizes (rd := rd) (lg := lg) S.toQPlanned
  rw [permVals_eq S.toQPlanned]
  have hn : Q.parts.native .perm =
      if D.perm.vals.isEmpty then [] else Midfall.Ir.Qvm.permBodyPC natP D.perm := by
    rw [S.parts.parts]; rfl
  by_cases hm : D.perm.m = 0
  · have h0 : (permA).zs = [] := List.length_eq_zero_iff.mp (hz.m.trans hm)
    have h1 : permVals permA = [] := by simp [permVals, permBoundary, permLinks, h0]
    have h2 : Q.parts.native .perm = [] := by
      rw [hn]; split <;> simp [Midfall.Ir.Qvm.permBodyPC, hm]
    rw [h1, h2]
    exact .nil C env ω
  · have hv : D.perm.vals.isEmpty = false := by
      cases hv : D.perm.vals with
      | cons a l => rfl
      | nil =>
          have h3 := hz.sets
          have h4 := hz.pos
          rw [show D.perm.n = 0 by simp [PermPlan.n, hv], Nat.zero_add,
            Nat.div_eq_of_lt (by omega)] at h3
          exact absurd h3 hm
    have hb : toACodeL (Q.parts.native .perm) = [.block (toACodeL (permHeadPC natP D.perm) ++
        (toACodeL (permTablesPC natP D.perm) ++ (toACodeL (permBoundaryPC natP D.perm) ++
          (toACodeL (permContPC natP D.perm) ++ toACodeL (permSetsPC natP D.perm)))))] := by
      rw [hn, hv]
      simp [Midfall.Ir.Qvm.permBodyPC, hm, toACodeL, PCode.toACode,
        Midfall.Ir.toACodeL_append, List.append_assoc]
    rw [hb]
    refine AddsBetween.block (Out := fun _ => True)
      (W := fun k => stackPW (D.perm.kDelta + 1) k ∨ numerW k) C env ω permW fun V0 hr hy => ?_
    -- what each part writes is not what the later ones read
    have hd : ∀ {W : Slot → Prop}, (∀ i, ¬ W (.mem "data" i)) → Stable W inputs :=
      fun h => quotIn_stable' p _ h
    have ht : ∀ {W : Slot → Prop}, (∀ i < D.perm.kDelta, ¬ W (.mem "stack" i)) →
        Stable W (PermTabs D.perm permA) := by
      intro W h σ σ' e t
      have h1 : D.perm.kCur = 2 * D.perm.n := rfl
      have h2 : D.perm.kNext = D.perm.kCur + D.perm.m := rfl
      have h3 : D.perm.kLast = D.perm.kNext + D.perm.m := rfl
      have h4 : D.perm.kDelta = D.perm.kLast + (D.perm.m - 1) := rfl
      exact ⟨fun j hj => (e _ (h _ (by omega))).trans (t.vals j hj),
        fun j hj => (e _ (h _ (by omega))).trans (t.sigmas j hj),
        fun j hj => (e _ (h _ (by omega))).trans (t.cur j hj),
        fun j hj => (e _ (h _ (by omega))).trans (t.next j hj),
        fun j hj => (e _ (h _ (by omega))).trans (t.last j hj)⟩
    have hs : ∀ {W : Slot → Prop}, (∀ i, ¬ W (.mem "data" i)) →
        (∀ i < D.perm.kDelta, ¬ W (.mem "stack" i)) →
        Stable W (fun σ => inputs σ ∧ PermTabs D.perm permA σ) :=
      fun h h' σ σ' e t => ⟨hd h σ σ' e t.1, ht h' σ σ' e t.2⟩
    have hN : Stable numerW (fun σ => inputs σ ∧ PermTabs D.perm permA σ) :=
      hs (fun i h => by simp [numerW] at h) fun i _ h => by simp [numerW] at h
    have a3 := (permSets_adds (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S hr hy)
    have a2 := (permLinks_adds (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S hr
      hy).append a3 hN fun _ h _ => h
    have a1 := (permBoundary_adds (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S hm hr
      hy).append a2 hN fun _ h _ => h
    have a0 := (permTables_sem (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S).append a1
      (hd fun i h => by obtain ⟨j, -, h⟩ := h; simp at h) fun _ h h' => ⟨h, h'⟩
    have a := a0.mono (W' := fun k => stackPW (D.perm.kDelta + 1) k ∨ numerW k)
      (Out' := fun _ => True) (I' := (· = permHead natP D.perm ++ V0))
      (O' := fun V => ∃ A, V = A ++ V0) (by
        rintro k (⟨i, hi, rfl⟩ | h | h | h | rfl)
        · exact .inl ⟨i, by omega, rfl⟩
        · exact .inr h
        · exact .inr h
        · exact .inr h
        · exact .inl ⟨D.perm.kDelta, by omega, rfl⟩) (fun _ h => h)
      (by
        rintro V ⟨v, z, rfl⟩
        exact ⟨("q_perm_zn", z) :: ("q_perm_eval", v) :: permHead natP D.perm, rfl⟩) fun _ h => h
    intro acc V σ hV hin ha
    subst hV
    obtain ⟨V', σ', e, h1, h2, h3, h4⟩ := a acc _ σ rfl hin ha
    refine ⟨V', σ', ?_, h1, h2, ?_, h4⟩
    · rw [semL_seqM, seqM, permHead_sem]
      simpa only [← semL_seqM] using e
    · simpa [onMain, permVals, List.append_assoc] using h3

/-- **The lookups' body adds the lookups' identities.**  -/
theorem lookups_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg inputs rd.y (onMain (lookupIds vals vk.cs vk.csDegree))
      (semL C env ω (toACodeL (Q.parts.native .lookup))) := by
  obtain ⟨zs, h1, h2, h3⟩ := lkRels (rd := rd) (lg := lg) S.toQPlanned
  have hn : Q.parts.native .lookup = Midfall.Ir.Qvm.lookupBodyPC natP D.lookups := by
    rw [S.parts.parts]; rfl
  have ht : onMain (lookupIds vals vk.cs vk.csDegree) =
      zs.flatMap fun z => onMain (lookupVals vals z.2.1 z.2.2) := by
    rw [lookupIds, ← h2, List.flatMap_map]
    simp [onMain, List.map_flatMap]
  by_cases hl : D.lookups = []
  · have h0 : zs = [] := by simpa [hl] using h1
    rw [ht, hn, h0, hl]
    exact .nil C env ω
  · have hw : 3 * maxParallel D.lookups ≤ Q.cfg.nstack := by
      have h5 := (quotFacts S.toQPlanned).scratch
      have h6 : D.lookups.isEmpty = false := by simpa using hl
      simp only [Midfall.Gen.Quotient.scratchWords, h6, Bool.false_eq_true, ite_false] at h5
      exact (Nat.le_max_right ..).trans h5
    have hb : toACodeL (Q.parts.native .lookup) =
        [.block (toACodeL (lookupHeadPC natP (maxParallel D.lookups)) ++
          zs.flatMap fun z => toACodeL [lookupPC natP (maxParallel D.lookups) z.1])] := by
      have h6 : D.lookups.isEmpty = false := by simpa using hl
      have h7 : ∀ l : List LookupPlan, toACodeL (l.map (lookupPC natP (maxParallel D.lookups))) =
          l.flatMap fun z => toACodeL [lookupPC natP (maxParallel D.lookups) z] := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.flatMap_cons, ← ih]; rfl
      rw [hn, Midfall.Ir.Qvm.lookupBodyPC, h6]
      simp only [Bool.false_eq_true, ite_false, toACodeL, PCode.toACode,
        Midfall.Ir.toACodeL_append, h7]
      rw [← h1, List.flatMap_map]
    rw [hb, ht]
    refine AddsBetween.block (Out := fun _ => True)
      (W := fun k => stackPW (3 * maxParallel D.lookups) k ∨ numerW k) C env ω permW
      fun V0 hr hy => ?_
    have a := AddsBetween.flatMap (cfg := Q.cfg) (In := inputs) (y := rd.y)
      (W := fun k => stackPW (3 * maxParallel D.lookups) k ∨ numerW k)
      (I := (· = lkHead natP (maxParallel D.lookups) vals ++ V0))
      (quotIn_stable' p _ fun i h => by
        rcases h with ⟨j, -, h⟩ | h
        · simp at h
        · simp [numerW] at h) C env ω
      (fun z => toACodeL [lookupPC natP (maxParallel D.lookups) z.1])
      (fun z => onMain (lookupVals vals z.2.1 z.2.2)) zs fun z hz => by
        have hs := lk_sizes S (l := z.1) (h1 ▸ List.mem_map_of_mem hz)
        exact lookup_adds S hr hy hw (h3 z hz) hs.1 hs.2
    intro acc V σ hV hin ha
    subst hV
    obtain ⟨V', σ', e, h4, h5, h6, h7⟩ := a acc _ σ rfl hin ha
    refine ⟨V', σ', ?_, ⟨_, h4⟩, h5, h6, h7⟩
    rw [semL_seqM, seqM, lkHead_sem (vk := vk) C env ω _ hr hin]
    exact e

/-- **The three families have as many identities as the compiler counted.** The compiler does not
    look at these identities; it counts them (`countsOf`) to know the powers of `y`. With `s > 0`
    products the permutation has `2 + (s - 1) + s` identities. -/
theorem counts_eq (S : QPlanned p vk Q D) {n : Midfall.Gen.Quotient.Counts}
    (hn : countsOf vk.cs vk.csDegree = .ok n) :
    (permIds vals vk.cs vk.csDegree frDelta).length = n.perm ∧
      (lookupIds vals vk.cs vk.csDegree).length = n.lookup ∧
      (trashIds vals vk.cs).length = n.trash := by
  refine ⟨?_, lookupIds_length S hn, ?_⟩
  · have hz := permSizes (rd := rd) (lg := lg) S
    obtain ⟨m, h1, h⟩ := bind_ok hn
    obtain ⟨l, -, h⟩ := bind_ok h
    cases h
    have hc : vk.cs.permutation.columns.size = D.perm.n := by rw [← hz.n]; simp [permArgOf]
    have hd : vk.csDegree - 2 = D.perm.chunk := hz.chunk
    have h2 := hz.sets
    have h3 := hz.pos
    rw [← hz.m] at h2
    have hl : (permVals permA).length =
        if (permA).zs.length = 0 then 0 else 2 + ((permA).zs.length - 1) + (permA).zs.length := by
      cases h : (permA).zs with
      | nil => simp [permVals, permBoundary, permLinks, h]
      | cons z zs => simp [permVals, permBoundary, permLinks, h]; omega
    rw [permVals_eq S, hl, h2]
    unfold Midfall.Gen.Quotient.permCount at h1
    rw [hc, hd] at h1
    split at h1
    · cases h1
    split at h1
    · next h0 =>
      cases h1
      rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; rfl
    · next h0 =>
      cases h1
      have : 0 < (D.perm.n + D.perm.chunk - 1) / D.perm.chunk := Nat.div_pos (by omega) h3
      rw [ite_eq_right (by omega)]
  · obtain ⟨h1, h2⟩ := trashIds_eq S rd lg
    obtain ⟨m, -, h⟩ := bind_ok hn
    obtain ⟨l, -, h⟩ := bind_ok h
    cases h
    simp [h2, h1]

/-- **The block, for given inputs** `rd` and `lg`: see `quotient_refines`.  -/
theorem quotient_sem (S : QSetting C p vk Q D) {V : Vars}
    {σ : Store} (hV : Flags V) (hi : inputs σ) :
    ∃ σ', semL C env ω [(quotientBlockPC Q.cfg Q.prog Q.parts).toACode] V σ = .next V σ' ∧
      RepQuot p (quotientT p vk frDelta rd lg) σ' ∧ ∀ k, ¬ quotW p k → σ' k = σ k := by
  have hf := quotFacts S.toQPlanned
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  obtain ⟨c₁, c₂, c₃⟩ := counts_eq S.toQPlanned K.count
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
    (fun _ h => evalWords_of_quotIn S.toQPlanned h) K.count c₁ c₂ (native_adds S) (permBody_adds S)
    (lookups_adds S) hV.2
  have b₃ := (trash_adds (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) S).inner V
  obtain ⟨V₂, σ₂, e₂, h₂, -, a₂, f₂⟩ :=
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
  fun _ _ _ hV hi => quotient_sem S hV hi

end

end Midfall.Proofs.Algebra.Stages
