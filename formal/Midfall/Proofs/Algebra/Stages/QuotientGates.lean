import Midfall.Proofs.Algebra.Stages.QuotientPlan
import Midfall.Proofs.Quotient.Correct

/-!
# Midfall.Proofs.Algebra.Stages.QuotientGates: the gates, and the interpreter's program

## Purpose
The compiler's theorem (`compile_correct`) says what the interpreter's program computes, for native
bodies whose meaning is a hypothesis. This file puts it in the form that the statements about the
quotient block have (`AddsBetween`), with the identities of the typed stage: the program and the
code around it add the gates after the inline ones, then the identities of the permutation, then
those of the lookups. Layer: algebra (SPEC §10).

## Main definitions
* `gateItems`: the gates' identities with the values of the typed stage and the compiler's gaps.

## Main statements
* `gate_targets`: the typed stage gives a gate the compiler's target. `gate_refs`: the Reference's
  walk over the gates returns the identities of the typed stage.
* `ident_index`: a native call that the program makes has a native gate.
* `loop_adds`: **the interpreter adds the identities of its program.**

## Proof strategy
`gate_targets` and `gate_refs` are inductions over the gates and their polynomials.

`loop_adds`: `loop_sem_on` says that the loop is the run `Qvm.run`, with the store that each native
body leaves (`natOf`); `compile_correct` says what this run does to the accumulators. A body's
meaning is needed where it is called: there, by the last part of `compile_correct`, the inputs are
unchanged and the accumulators have some values, so the body's statement (`AddsTerms`) applies.

## Assumptions
None. The meaning of the native bodies is a hypothesis of `loop_adds`; the files of
`Stages/Quotient/` prove it.

## Not covered
The native bodies, the inline gates, the lines before and after the interpreter.

## References
`Midfall/Proofs/Quotient/Correct.lean`, `Midfall/Proofs/Algebra/Meaning/Quotient/Run.lean`;
SPEC §7.1, §7.4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Ir
open Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### The gates' identities -/

section Gates
variable {a : IdIn (Fr r)} {cs : ConstraintSystem (Fr r)} {L : QLayout} {gs : List (GateId r)}

/-- **The gates' identities with the compiler's gaps**: the targets and gaps of the compiled program
    `P`, the values of the typed stage. The inline gates are the first ones. -/
def gateItems (a : IdIn (Fr r)) (cs : ConstraintSystem (Fr r))
    (P : Midfall.Gen.Quotient.Program r) : List (Item r) :=
  P.items ((gateIdsT a cs).map (·.2))

/-- The target of a gate that the compiler accepts. -/
theorem gateTargetT_eq {g : Gate (Fr r)} {t : Target} (h : targetOf (selectorCols cs) g = .ok t) :
    gateTargetT cs g = t := by rw [gateTargetT, h]; rfl

/-- One gate of the compiler: all its polynomials were lowered, and all have the gate's target. -/
theorem gateIdsOf_spec {g : Gate (Fr r)} {l : List (GateId r)} (h : gateIdsOf cs L g = .ok l) :
    ∃ t, targetOf (selectorCols cs) g = .ok t ∧
      List.Forall₂ (fun e i => lower cs L e = .ok i.expr ∧ i.target = t) g.polys.toList l := by
  obtain ⟨t, h1, h⟩ := bind_ok h
  refine ⟨t, h1, (mapM_ok h).imp fun e i h => ?_⟩
  obtain ⟨x, h2, h⟩ := bind_ok h
  cases h
  unfold liftQ Except.mapError at h2
  split at h2 <;> cases h2
  exact ⟨by assumption, rfl⟩

/-- **The gates' targets are the compiler's**, in the same order, one for each polynomial. -/
theorem gate_targets (h : Midfall.Gen.Quotient.gateIds cs L = .ok gs) :
    (gateIdsT a cs).map (·.1) = gs.map (·.target) := by
  obtain ⟨gss, h1, h2⟩ := bind_ok h
  clear h
  cases h2
  replace h1 := mapM_ok h1
  unfold gateIdsT
  generalize cs.gates.toList = l at h1 ⊢
  induction h1 with
  | nil => rfl
  | @cons g x l gss h1 _ ih =>
    obtain ⟨t, ht, h2⟩ := gateIdsOf_spec h1
    rw [List.flatMap_cons, List.map_append, ih, List.flatten_cons, List.map_append]
    congr 1
    rw [gateTargetT_eq ht, Gate.polynomials]
    clear h1 ih
    generalize g.polys.toList = es at h2 ⊢
    induction h2 with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, h.2]; exact congrArg _ ih

/-- **Every polynomial of every gate was lowered, and every gate has a target.** -/
theorem gate_lowered (h : Midfall.Gen.Quotient.gateIds cs L = .ok gs) :
    ∀ g ∈ cs.gates.toList, (∃ t, targetOf (selectorCols cs) g = .ok t) ∧
      ∀ e ∈ g.polynomials.toList, ∃ x, lower cs L e = .ok x := by
  obtain ⟨gss, h1, -⟩ := bind_ok h
  clear h
  replace h1 := mapM_ok h1
  generalize cs.gates.toList = l at h1 ⊢
  induction h1 with
  | nil => simp
  | @cons g x l gss h1 _ ih =>
    obtain ⟨t, ht, h2⟩ := gateIdsOf_spec h1
    refine List.forall_mem_cons.2 ⟨⟨⟨t, ht⟩, ?_⟩, ih⟩
    rw [Gate.polynomials]
    clear h1 ih
    generalize g.polys.toList = es at h2 ⊢
    induction h2 with
    | nil => simp
    | cons h _ ih => exact List.forall_mem_cons.2 ⟨⟨_, h.1⟩, ih⟩

/-- **The Reference's walk over the gates returns the identities of the typed stage.**

    In words: let the evaluator `cb` give every polynomial of every gate its value `exprT`, and let
    every gate have a target. Then the gates' part of `partiallyEvaluateIdentities` (`refGates`)
    succeeds, and returns the values with the columns of the targets' selectors.

    Used by `loop_adds`, and by the comparison with the Reference (`partiallyVia_ok`,
    `Stages/QuotientV/Identities.lean`). -/
theorem gate_refs {cb : Expression.Callbacks (Fr r) (Except Fault (Fr r))}
    (h : ∀ g ∈ cs.gates.toList, (∃ t, targetOf (selectorCols cs) g = .ok t) ∧
      ∀ e ∈ g.polynomials.toList, Expression.evaluate cb e = .ok (exprT a e)) :
    refGates cb cs.gates =
      .ok ((gateIdsT a cs).map fun i => (i.1.key (selectorCols cs), i.2)).toArray := by
  -- Strategy: induction on the gates, for every start of the Reference's list.
  unfold refGates gateIdsT
  suffices hg : ∀ (l : List (Gate (Fr r))) (acc : Array (Option Nat × Fr r)),
      (∀ g ∈ l, (∃ t, targetOf (selectorCols cs) g = .ok t) ∧
        ∀ e ∈ g.polynomials.toList, Expression.evaluate cb e = .ok (exprT a e)) →
      l.foldlM (init := acc) (fun acc g => do
        let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
        let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
        let simples := sels.map (fun s => s.index)
        let selIdx := match simples with | x :: _ => some x | [] => none
        pure (acc ++ (es.map fun e => (selIdx, e)))) =
      Except.ok (ε := Fault) (acc ++ ((l.flatMap fun g =>
        g.polynomials.toList.map fun e => (gateTargetT cs g, exprT a e)).map
          fun i => (i.1.key (selectorCols cs), i.2)).toArray) by
    exact (hg _ #[] h).trans (by rw [Array.empty_append])
  clear h
  intro l
  induction l with
  | nil => intro acc _; simp; rfl
  | cons g l ih =>
    intro acc h
    obtain ⟨⟨⟨t, ht⟩, h1⟩, h2⟩ := List.forall_mem_cons.1 h
    have h3 : List.Forall₂ (fun e y => Expression.evaluate cb e = .ok y) g.polynomials.toList
        (g.polynomials.toList.map (exprT a)) := by
      clear h ih
      generalize g.polynomials.toList = es at h1 ⊢
      induction es with
      | nil => exact .nil
      | cons e es ih =>
        obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h1
        exact .cons h1 (ih h2)
    rw [List.foldlM_cons, mapExceptArray_ok h3]
    refine (ih _ h2).trans ?_
    rw [List.flatMap_cons, List.map_append, gateTargetT_eq ht]
    have hk := (targetOf_key ht).1
    simp only [List.map_map, Function.comp_def, hk, List.map_toArray, Array.append_assoc,
      List.append_toArray]
    rfl

end Gates

/-! ### The interpreter -/

section Loop
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {vk : VerifyingKey (Fr r) G}
  {Q : QuotientBlock} {D : QSteps}

/-- The compiler's result, for the typed key. -/
theorem QPlanned.compiled (S : QPlanned p vk Q D) :
    compile vk.cs vk.csDegree p.qWords.toQLayout D.forms = .ok D.program := by
  rw [← S.cs, ← S.deg]; exact S.parts.program

/-- **The values of the gates are those of the lowered polynomials**, in a store with the
    evaluations: the Reference's evaluator succeeds on every polynomial.

    `cfg` is any memory whose region `data` has the evaluations `a`; the statement is about the key
    and the plan alone, and holds for both quotients. -/
theorem gate_values {pp : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
    (S : QCommon p vk pp ls ts) {cfg : QCfg} {len : Nat} {a : IdIn (Fr r)} {dat : Nat → U256}
    (hE : EvalWords cfg len vk.cs p.qWords.toQLayout a.advice a.fixed a.inst a.chal dat) :
    ∀ g ∈ vk.cs.gates.toList, (∃ t, targetOf (selectorCols vk.cs) g = .ok t) ∧
      ∀ e ∈ g.polynomials.toList, Expression.evaluate
        (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e = .ok (exprT a e) := by
  obtain ⟨gs, hg⟩ := S.gates
  intro g hm
  obtain ⟨h1, h2⟩ := gate_lowered hg g hm
  refine ⟨h1, fun e he => ?_⟩
  obtain ⟨x, hx⟩ := h2 e he
  have := (lower_correct (lt_word r_frMod) hE hx).1
  rw [exprT, this]; rfl

/-- **A native call that the program makes has a native gate.** -/
theorem ident_index (S : QSetting C p vk Q D) {vs : List (Fr r)}
    (hv : vs.length = D.program.gates.length) {j k : Nat}
    (hj : Q.prog[j]? = some (.native (.ident k))) :
    ∃ i, (nativeItems (D.forms.zip (D.program.items vs)))[k]? = some i := by
  obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  have hw := S.wf
  simp only [Midfall.Ir.Qvm.wf, Bool.and_eq_true] at hw
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hj
  have h := ((wfFrom_iff Q.cfg _ Q.prog).mp hw.2).1 j hl
  rw [e] at h
  simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : Q.cfg.nident = D.program.natives := by rw [S.parts.cfg]; rfl
  refine ⟨_, List.getElem?_eq_getElem ?_⟩
  rw [nativeItems_length (items_length K hv), ← K.native, ← hn]
  exact h.1

/-- **The interpreter adds the identities of its program.**

    In words: start from the variables that the prologue leaves, a store with the inputs `In`, and
    any accumulators. The registers, the loop and the two guards end normally, with the registers
    as new variables in front of the others; and they have added the gates after the inline ones,
    then the values `pv`, then the values `lv`, each in its place.

    Hypotheses:
    * `hIn`: the inputs are in slots that no piece writes.
    * `hE`: with the inputs, the store has the evaluations `a` where the compiler's layout says
      (`evalWords_of_quotIn`).
    * `hc`, `hpv`, `hlv`: one value for each identity that the compiler counted.
    * `hN`: the body of native gate number `k` adds its identity (`native_adds`).
    * `hP`, `hL`: the bodies of the two families add `pv` and `lv` (`permBody_adds`,
      `lookups_adds`).
      If a family has no identity, the body is not called and the hypothesis is about an empty list.

    What it does not say: that `pv` and `lv` are the Reference's values.

    Used by `quotient_sem`. -/
theorem loop_adds (S : QSetting C p vk Q D) {In : Store → Prop} (hIn : Stable pieceW In) {y : Fr r}
    {a : IdIn (Fr r)}
    (hE : ∀ σ, In σ → EvalWords Q.cfg (qLen Q) vk.cs p.qWords.toQLayout a.advice a.fixed a.inst
      a.chal fun k => σ (.mem .data k))
    {n : Counts} (hc : countsOf vk.cs vk.csDegree = .ok n) {pv lv : List (Fr r)}
    (hpv : pv.length = n.perm) (hlv : lv.length = n.lookup)
    (hN : ∀ k i, (nativeItems (D.forms.zip (gateItems a vk.cs D.program)))[k]? = some i →
      AddsTerms Q.cfg In y [i] (semL C env ω (toACodeL (Q.parts.native (.ident k)))))
    (hP : AddsTerms Q.cfg In y (onMain pv) (semL C env ω (toACodeL (Q.parts.native .perm))))
    (hL : AddsTerms Q.cfg In y (onMain lv) (semL C env ω (toACodeL (Q.parts.native .lookup))))
    {V0 : Vars} (hr : look V0 "r" = some rW) :
    AddsBetween Q.cfg pieceW In (fun _ => True) y
      ((gateItems a vk.cs D.program).drop (D.forms.count .inline) ++ onMain pv ++ onMain lv)
      (· = regVars Q.cfg (wd y) V0) (Inner V0 (wd y))
      (semL C env ω (toACodeL (qVmRegsPC Q.cfg (qLen Q) ++
        [qLoopPC Q.cfg Q.prog fun k => (Q.parts.native k).map .flush] ++ qEpiloguePC))) := by
  -- Strategy: see the head of the file. (1) `compile_correct` for the bodies' stores `natOf`; its
  -- values are the typed ones (`gate_refs`); (2) the loop is this run; (3) the registers and the
  -- guards, as in `block_sem`.
  intro acc V σ hV hin ha
  subst hV
  have F := quotFacts S.toQPlanned
  obtain ⟨-, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.compiled
  have hnp : Q.cfg.npow = powerWords D.program.maxPower := by rw [S.parts.cfg]; rfl
  obtain ⟨vs, v1, v2, v3⟩ := compile_correct r_frMod S.compiled S.parts.prog F.consts
    (by rw [F.nsel, F.cols]) (hE σ hin) (y := y) (fun g h0 h1 => ha.pow g (by omega) (by
      rw [hnp]; unfold powerWords; split <;> omega)) pieceW_scratch
  -- the values are the typed ones
  have hvs : vs = (gateIdsT a vk.cs).map (·.2) := by
    rw [gate_refs (gate_values S.toQPlanned.common (hE σ hin))] at v2
    have h := congrArg (List.map (·.2)) (Array.mk.inj (Except.ok.inj v2))
    rw [List.map_snd_zip (by simp [v1]), List.map_map] at h
    exact h.symm
  subst hvs
  -- the store of a body is the one its statement gives
  let nb : NK → List PCode := fun k => (Q.parts.native k).map .flush
  let nk := natOf C env ω Q.cfg (qLen Q) nb (wd y) V0
  have hbody : ∀ {k : NK} {ts : List (Item r)},
      AddsTerms Q.cfg In y ts (semL C env ω (toACodeL (Q.parts.native k))) →
      ∀ (off : Nat) (τ : Store) (B : Accs r), (∀ x, ¬ pieceW x → τ x = σ x) →
        HoldsAccs Q.cfg τ B →
        let V := natV k ++ Vq Q.cfg (qLen Q) ⟨off, 0, false⟩ 0 (wd y) V0
        semL C env ω (toACodeL (nb k)) V τ = .next V (nk k off τ) ∧
          HoldsAccs Q.cfg (nk k off τ) (B.foldAll y ts) ∧
          ∀ x, ¬ pieceW x → nk k off τ x = σ x := by
    intro k ts h off τ B hτ hB V
    obtain ⟨_, τ', e, ⟨rfl, h1⟩, h2⟩ := h B V τ
      (by cases k <;> simpa [V, natV, Vq, Midfall.Ir.look_cons] using hr)
      (by cases k <;> simp [V, natV, Vq, Midfall.Ir.look_cons]) (hIn σ τ hτ hin)
      ⟨hB, fun i h1 h2 => (hτ _ (pieceW_spow i)).trans (ha.pow i h1 h2)⟩
    have e' : semL C env ω (toACodeL (nb k)) V τ = .next V τ' := by rw [toACodeL_flush]; exact e
    have e2 : nk k off τ = τ' := by simp only [nk, natOf]; rw [show semL C env ω _ _ _ = _ from e']
    rw [e2]
    exact ⟨e', h1.toHoldsAccs, fun x hx => (h2 x hx).trans (hτ x hx)⟩
  obtain ⟨r1, r2, r3⟩ := v3 hc hpv hlv (nat := nk)
    (fun k i hk off τ B h1 h2 => (hbody (hN k i hk) off τ B h1 h2).2)
    (fun _ off τ B h1 h2 => (hbody hP off τ B h1 h2).2)
    (fun _ off τ B h1 h2 => (hbody hL off τ B h1 h2).2) ha.toHoldsAccs 0
  -- the loop
  have hl := loop_sem_on C env ω S.wf nb nk 0 (wd y) V0 σ fun j k hj => by
    obtain ⟨⟨B, hB⟩, hk⟩ := r3 j (List.getElem?_eq_some_iff.1 hj).1.le
    rw [hr]
    refine ⟨[], ?_⟩
    cases k with
    | perm => exact (hbody hP _ _ B hk hB).1
    | lookup => exact (hbody hL _ _ B hk hB).1
    | ident k =>
      obtain ⟨i, hi⟩ := ident_index S v1 hj
      exact (hbody (hN k i hi) _ _ B hk hB).1
  rw [hr] at hl
  -- the registers and the guards
  let σ' := (Qvm.run Q.cfg (qLen Q) nk rW (wd y) Q.prog 0 σ Q.prog.length).2
  let t' := (Qvm.run Q.cfg (qLen Q) nk rW (wd y) Q.prog 0 σ Q.prog.length).1
  have hwf := S.wf
  simp only [Midfall.Ir.Qvm.wf, Bool.and_eq_true] at hwf
  have hend := ((wfFrom_iff Q.cfg _ Q.prog).mp hwf.2).2
  simp only [Bool.not_eq_true'] at hend
  have hfin : absAt Q.prog Q.prog.length =
      ⟨(encodeProg Q.prog).length, (absAt Q.prog Q.prog.length).depth, false⟩ := by
    have ho := off_end (prog := Q.prog)
    cases e : absAt Q.prog Q.prog.length; simp_all
  rw [hfin] at hl
  refine ⟨Vq Q.cfg (qLen Q) ⟨qLen Q, (absAt Q.prog Q.prog.length).depth, false⟩ t' (wd y) V0, σ',
    ?_, ⟨⟨⟨_, rfl⟩, by simpa [Vq, Midfall.Ir.look_cons] using hr,
      by simp [Vq, Midfall.Ir.look_cons]⟩, trivial, ⟨r1, fun i h1 h2 =>
        (r2 _ (pieceW_spow i)).trans (ha.pow i h1 h2)⟩⟩, r2⟩
  have hpre : Vq Q.cfg (encodeProg Q.prog).length QAbs.init 0 (wd y) V0 =
      [("q_has_top", 0#256), ("q_top", 0#256),
       ("q_sp", BitVec.ofNat 256 (Q.cfg.stackAddr (qLen Q))),
       ("q_end", BitVec.ofNat 256 Q.cfg.progAddr + BitVec.ofNat 256 (qLen Q)),
       ("q_pc", BitVec.ofNat 256 Q.cfg.progAddr)] ++ regVars Q.cfg (wd y) V0 := by
    simp [Vq, QAbs.init, regVars, Yul.bv_add, qLen]
  rw [hpre] at hl
  simp only [List.cons_append, List.nil_append, regVars] at hl
  simp [toACodeL_append, qVmRegsPC_toACode, semL, ACode.sem, AExpr.eval, regVars, look_cons, av,
    al, aadd, toACodeL, Op2.eval, hl, nb]
  simp [qEpiloguePC_toACode, semL, ACode.sem, AExpr.eval, Vq, look_cons, Op1.eval, Op2.eval,
    b2w, av, qLen, σ', t']

end Loop

end Midfall.Proofs.Algebra.Stages
