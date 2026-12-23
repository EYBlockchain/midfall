import Midfall.Proofs.Algebra.Stages.Quotient.GatesLists
import Midfall.Proofs.Algebra.Stages.Quotient.GatesWords

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Gates: the gates in generated code add their identities

## Purpose
Some gates are not in the interpreter's program: the first ones are lines before the interpreter
(inline), and others are bodies that the interpreter calls (native). This file proves that each adds
its identity to the accumulators, with the value of the typed stage. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `selFold_adds`: the fold into a bucket, as `mainFold_adds` for the main accumulator.
* `ident_adds`: **one printed gate adds its identity.**
* `idents_add`: a list of printed gates adds a list of identities.
* `inline_adds`, `native_adds`: the inline gates, and the body of a native gate.

## Proof strategy
A gate is a block that stores the gate's value in the first word of the stack region, then a fold.
The value is the compiler's theorem `gateIdent_sem`, whose memory is the one of
`evalWords_of_quotIn`. The scratch word is no accumulator, so the fold starts from the same
accumulators; it is run by computation. The lists are `identsOf_items`.

## Assumptions
None.

## Not covered
The gates in the interpreter's program: `loop_adds` (`Stages/QuotientGates.lean`).

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean` (`identPC`, `selFoldPC`),
`Midfall/Proofs/Quotient/Lines.lean` (`gateIdent_sem`); Rust `src/lowering/quotient.rs:932-1054`;
SPEC §7.4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-- **The fold into a bucket** (`selFoldPC`): it adds one identity with target `s`, gap `gap` and
    the value `v`.

    In words: let the first word of the stack region hold the value `v` of an identity, and let the
    bucket `s` exist. Then the lines multiply the main accumulator by `y`, multiply the bucket by
    `y^gap` (no line for the gap 0) and add `v` to it. They change these two words only, and the
    variables they declare are gone at the end.

    `hg`: the power is in the table (`QuotFacts.gaps`). For the main accumulator see
    `mainFold_adds`. -/
theorem selFold_adds (C : Ctx) (env : ExecEnv) (ω : Oracle) {cfg : QCfg} (M : MainMap) {s : ℕ}
    {gap : Option ℕ} {y v : Fr r} {a : Accs r} {V : Vars} {σ : Store} (hr : look V "r" = some rW)
    (hy : look V "y" = some (wd y)) (ha : AccRep cfg y a σ) (hs : s < cfg.nsel)
    (hg : gap.getD 0 = 0 ∨ gap.getD 0 < cfg.npow) (hv : σ (.mem .stack 0) = wd v) :
    ∃ σ', semL C env ω (toACodeL (selFoldPC M s (gap.getD 0))) V σ = .next V σ' ∧
      AccRep cfg y (a.foldAll y [⟨.sel s, gap, v⟩]) σ' ∧
      ∀ k, k ≠ .mem .numer 0 → k ≠ .mem .sel s → σ' k = σ k := by
  have hm : σ (.mem .numer 0) = wd a.main := ha.main
  have hb : σ (.mem .sel s) = wd (a.bucket s) := ha.bucket s hs
  refine ⟨(σ.set (.mem .numer 0) (wd (a.main * y))).set (.mem .sel s)
    (wd (a.bucket s * y ^ gap.getD 0 + v)), ?_, ⟨⟨?_, fun s' hs' => ?_⟩, fun i h1 h2 => ?_⟩,
    fun k h1 h2 => ?_⟩
  · by_cases h0 : gap.getD 0 = 0
    · simp [selFoldPC, advancePC, scratchPX, h0, toACodeL, PCode.toACode, semL, ACode.sem,
        PExpr.toAExpr, AExpr.eval, pmulmod, paddmod, pm, pv, hr, hy, hm, wd_mul, look_cons,
        Store.set, hb, hv, wd_add, restoreV, Nat.add_assoc]
    · have hp := ha.pow _ (by omega : 1 ≤ gap.getD 0) (hg.resolve_left h0)
      simp [selFoldPC, advancePC, scratchPX, h0, toACodeL, PCode.toACode, semL, ACode.sem,
        PExpr.toAExpr, AExpr.eval, pmulmod, paddmod, pm, pv, hr, hy, hm, wd_mul, look_cons,
        Store.set, hb, hv, wd_add, restoreV, hp, vset, Nat.add_assoc]
  · simp [Store.set, Accs.foldAll, Accs.fold]; rfl
  · by_cases h : s' = s
    · subst h; simp [Store.set, Accs.foldAll, Accs.fold]; rfl
    · simpa [Store.set, Accs.foldAll, Accs.fold, h] using ha.bucket s' hs'
  · simpa [Store.set] using ha.pow i h1 h2
  · simp [Store.set, h1, h2]

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan}
  {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- **One gate in generated code adds its identity.**

    In words: let the generator have made the identity `i` from the polynomial `e` of a gate, with
    the target `t` and the gap `gap`. The lines of `i` store the gate's value in the first word of
    the stack region and fold it: into the main accumulator, or into the bucket of `t`. So they add
    the identity with this target, this gap and the value `exprT e` of the typed stage.

    Hypotheses:
    * `hn`, `hi`: the two steps of the generator for this gate.
    * `ht`, `hg`: the bucket exists and the power is in the table (from the planner, `IdentFor`).
    * `hh`: the helpers that the lines call are in the table of functions, as printed.

    Used by `idents_add`. -/
theorem ident_adds (S : QSetting C p vk Q D) {e : Expression (Fr r)} {n : NExpr} {t : Target}
    {gap : Option Nat} {i : QIdent} (hn : lowerN vk.cs p.qWords.toQLayout e = .ok n)
    (hi : boundIdent (gateIdent n t gap) = .ok i) (ht : ∀ s, t = .sel s → s < Q.cfg.nsel)
    (hg : gap.getD 0 = 0 ∨ gap.getD 0 < Q.cfg.npow)
    (hh : ∀ s ∈ i.steps, ∀ f, s.helper = some f → C.F.lookup f.name = some (PFn.sig f).2) :
    AddsTerms Q.cfg (QuotIn p (rd, lg)) rd.y [⟨t, gap, exprT vals e⟩]
      (semL C env ω (toACodeL (identPC p.quotientMap.toMainMap i))) := by
  intro a V σ hr hy hin ha
  obtain ⟨v, h1, h2⟩ := gateIdent_sem env ω r_frMod hn hi p.quotientMap.toMainMap
    (quotFacts S.toQPlanned).base.symm V σ (evalWords_of_quotIn S.common S.dataAt hin) hr hh
  obtain rfl : exprT vals e = v := by rw [exprT, h1]; rfl
  have htg : i.target = t.toQ gap := by
    unfold boundIdent at hi; split at hi <;> cases hi; rfl
  -- the scratch word is not one of the accumulators
  have ha' : AccRep Q.cfg rd.y a (σ.set (.mem .stack 0) (wd (exprT vals e))) :=
    ⟨⟨by simpa [Store.set] using ha.main, fun s hs => by simpa [Store.set] using ha.bucket s hs⟩,
      fun i h1 h2 => by simpa [Store.set] using ha.pow i h1 h2⟩
  have hw : ∀ k, ¬ pieceW k → (σ.set (.mem .stack 0) (wd (exprT vals e))) k = σ k := fun k hk => by
    have : k ≠ .mem .stack 0 := fun h => hk ⟨0, .inr (.inr h)⟩
    simp [Store.set, this]
  have hc : ∀ cs : List PCode, semL C env ω
      (toACodeL (identEvalPC p.quotientMap.toMainMap i :: cs)) V σ =
      semL C env ω (toACodeL cs) V (σ.set (.mem .stack 0) (wd (exprT vals e))) := fun cs => by
    rw [toACodeL, semL_cons_next _ h2]; rfl
  unfold identPC RunsTo
  rw [hc, htg]
  cases t with
  | main =>
    obtain ⟨σ', e1, e2, e3⟩ := mainFold_adds C env ω p.quotientMap.toMainMap
      (e := scratchPX p.quotientMap.toMainMap) (v := exprT vals e) hr hy ha' fun w => by
        simp [scratchPX, PExpr.toAExpr, AExpr.eval, Store.set]
    exact ⟨_, σ', e1, ⟨rfl, e2⟩, fun k hk =>
      (e3 k fun h => hk ⟨0, .inl h⟩).trans (hw k hk)⟩
  | sel s =>
    obtain ⟨σ', e1, e2, e3⟩ := selFold_adds C env ω p.quotientMap.toMainMap (v := exprT vals e) hr
      hy ha' (ht s rfl) hg (by simp [Store.set])
    exact ⟨_, σ', e1, ⟨rfl, e2⟩, fun k hk =>
      (e3 k (fun h => hk ⟨0, .inl h⟩) fun h => hk ⟨s, .inr (.inl h)⟩).trans (hw k hk)⟩

/-- **A list of printed gates adds a list of identities**, when each gate is made for the identity
    with the same number, and the helpers that its lines call are in the table of functions. -/
theorem idents_add (S : QSetting C p vk Q D) {is : List QIdent} {zs : List (Item r)}
    (h : List.Forall₂ (IdentFor p vk Q vals) is zs)
    (hh : ∀ i ∈ is, ∀ f ∈ helpersOf (identPC p.quotientMap.toMainMap i),
      C.F.lookup f.name = some (PFn.sig f).2) :
    AddsTerms Q.cfg (QuotIn p (rd, lg)) rd.y zs
      (semL C env ω (toACodeL (is.flatMap (identPC p.quotientMap.toMainMap)))) := by
  induction h with
  | nil => exact .nil C env ω
  | @cons i z is zs h _ ih =>
    obtain ⟨e, n, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.1 hh
    have h6 := ident_adds (env := env) (ω := ω) (rd := rd) (lg := lg) S h1 h2 h4 h5
      fun s hs f hf => g1 f (helper_ident _ hs hf)
    rw [List.flatMap_cons, toACodeL_append, semL_seqM]
    rw [← h3] at h6
    exact h6.append (quotIn_stable p _) (ih g2)

/-- **The inline gates add their identities**, in order.

    In words: the lines before the interpreter's registers are the gates with the form `inline`.
    They are the first gates, so they add the first identities of the typed stage, as many as there
    are inline gates.

    Used by the theorem on the quotient block, `quotient_sem`. -/
theorem inline_adds (S : QSetting C p vk Q D) :
    AddsTerms Q.cfg (QuotIn p (rd, lg)) rd.y
      ((gateItems vals vk.cs D.program).take (D.forms.count .inline))
      (semL C env ω (toACodeL Q.parts.inline)) := by
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  have h := identsOf_items S.toQPlanned vals S.parts.inline
  rw [inlineItems_eq K.first (gateItems_length S.toQPlanned vals)] at h
  have hp : Q.parts.inline = D.inline.flatMap (identPC p.quotientMap.toMainMap) := by
    rw [S.parts.parts]; rfl
  rw [hp]
  refine idents_add S h fun i hi f hf => S.helpers f ?_
  rw [S.parts.helpers]
  refine helpersOf_mono (fun x hx => ?_) f hf
  simp only [QParts.lines, callsL_append, List.mem_append, hp]
  exact .inl (.inl (.inl (.inl (callsL_flatMap hi x hx))))

/-- **The body of a native gate adds its identity.**

    In words: call number `k` of the interpreter runs the lines of the gate with number `k` among
    those with the form `native`; they add the identity with this number among the typed identities
    of native gates (`nativeItems`).

    Used by `quotient_sem`, as the hypothesis `hN` of `loop_adds`. -/
theorem native_adds (S : QSetting C p vk Q D) (k : Nat) (i : Item r)
    (hk : (nativeItems (D.forms.zip (gateItems vals vk.cs D.program)))[k]? = some i) :
    AddsTerms Q.cfg (QuotIn p (rd, lg)) rd.y [i]
      (semL C env ω (toACodeL (Q.parts.native (.ident k)))) := by
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 (identsOf_items S.toQPlanned vals S.parts.native)
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have hl' : k < D.native.length := h1 ▸ hl
  have hp : Q.parts.native (.ident k) =
      [D.native[k]].flatMap (identPC p.quotientMap.toMainMap) := by
    rw [S.parts.parts]; simp [partsOf, hl']
  rw [hp]
  refine idents_add S (.cons (h2 k hl' hl) .nil) fun i hi f hf => S.helpers f ?_
  rw [S.parts.helpers]
  refine helpersOf_mono (fun x hx => ?_) f hf
  have hn : k < D.program.natives := by
    rw [K.native, ← nativeItems_length (gateItems_length S.toQPlanned vals)]
    exact hl
  have hx' := callsL_flatMap (f := fun k => Q.parts.native (.ident k)) (List.mem_range.2 hn) x
    (by rw [hp]; exact callsL_flatMap hi x hx)
  simp only [QParts.lines, callsL_append, List.mem_append]
  exact .inl (.inr hx')

end

end Midfall.Proofs.Algebra.Stages
