import Midfall.Proofs.Coverage.Sections.Direct.Names
import Midfall.Proofs.Coverage.Sections.Quotient.PlanWords
import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectSizes
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Key
import Midfall.Proofs.Domain
import Midfall.Proofs.Payload
import Midfall.Proofs.Quotient.Direct.Uses

/-!
# Midfall.Proofs.Coverage.Sections.Direct.OfPlan: a plan has all that the direct quotient needs

## Purpose
The triple of the section of the direct quotient has conditions on the memory map (`Fits`) and on
the program (`Sound`). This file proves them for every plan of the generator. Layer: coverage (SPEC
§3, §11).

## Main definitions
None.

## Main statements
* `recognize_reads`, `program_reads`: **what a gate reads has an evaluation in the proof, or is a
  challenge or the public inputs' evaluation**: the planner found an address for it.
* `Sound.of_plan`: **every evaluation that the functions read is a word of `data`.**
* `Fits.of_plan`: **the memory map has room, and the key's payload has the constants.**

## Proof strategy
A program is made from polynomials for which the planner found every address (`lowerN` succeeded),
and the recognizer adds no read. Every address that the planner gives to an evaluation is in `data`
(`Qvm.evalWord_in`). The limbs of a vector are queries of the key (`QuotientPlan.program_bases`).
The sizes in the memory map are those of the program (`DirectOf.sizes`). The key contract's payload
is the planner's list of words, and the constants are in it after the header.

## Assumptions
None beyond the hypotheses of the theorems.

## Not covered
That the planner succeeds (`QuotientPlan/DirectSizes.lean`).

## References
`Midfall/Gen/Plan/Direct/Recognize.lean`, `Midfall/Gen/Plan/Direct/Parts.lean` (`directSizes`),
`Midfall/Gen/Plan/Key.lean`; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics.EVM (U256)
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Gen.Quotient
open Midfall.Proofs.Quotient Midfall.Proofs.Quotient.Direct Midfall.Assumptions Midfall.Spec
open Midfall.Ir.Qvm hiding copyRunPC

/-! ### What the gates read -/

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {L : QLayout}

/-- **An evaluation or a challenge for which the planner has a word.** -/
def Known (cs : ConstraintSystem (Fr p)) (L : QLayout) (s : Read) : Prop :=
  ∃ k c rot w, s = readOf k c rot ∧ evalWord cs L k c rot = .ok (some w)

/-- The address of such an evaluation is that of its word. -/
theorem Known.addr {s : Read} (h : Known cs L s) {A : QuotientMap} {P : DProgram (Fr p)} :
    ∃ k c rot w, evalWord cs L k c rot = .ok (some w) ∧ (placed cs L A P).addr s = w.addr := by
  obtain ⟨k, c, rot, w, rfl, h⟩ := h
  refine ⟨k, c, rot, w, h, ?_⟩
  cases k <;> simp only [placed, readAddr, readOf]
  case challenge => rw [show evalWord cs L .challenge c 0 = _ from h]; rfl
  all_goals rw [h]; rfl

/-- **The recognizer adds no read**: what the expression reads was a query of the polynomial. A sum
    that became a call reads its vectors only. -/
theorem recognize_reads (bs : List (Limbs (Fr p))) {e : NExpr}
    (h : e.All fun k c rot w => evalWord cs L k c rot = .ok (some w)) :
    ∀ s ∈ (recognize bs e).reads, Known cs L s := by
  induction e with
  | const _ | selector _ => simp [recognize, DExpr.reads]
  | col k c rot w =>
      intro s hs
      simp only [recognize, DExpr.reads, List.mem_singleton] at hs
      exact ⟨k, c, rot, w, hs, h⟩
  | neg a ih => exact ih h
  | scaled a c ih =>
      intro s hs
      simp only [recognize, DExpr.reads, List.append_nil] at hs
      exact ih h.1 s hs
  | prod a b iha ihb =>
      intro s hs
      exact (List.mem_append.mp hs).elim (iha h.1 s) (ihb h.2 s)
  | sum a b iha ihb =>
      intro s hs
      rw [recognize] at hs
      cases hm : matchSum (F := Fr p) bs (.sum a b) with
      | none =>
          rw [hm] at hs
          exact (List.mem_append.mp hs).elim (iha h.1 s) (ihb h.2 s)
      | some d =>
          rw [hm, Option.getD_some] at hs
          -- A leaf is `sum` or `pairs`, which read nothing outside their vectors.
          simp only [matchSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
          obtain ⟨ts, -, hm⟩ := hm
          split at hm
          · simp only [matchLinear, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at hm
            obtain ⟨_, -, _, -, v, -, _, -, rfl⟩ := hm
            simp [DExpr.reads] at hs
          · simp only [Option.bind_eq_some_iff, matchPairs, Option.bind_eq_bind,
              Option.pure_def, Option.some.injEq] at hm
            obtain ⟨_, -, x, -, y, -, _, -, _, -, rfl⟩ := hm
            simp [DExpr.reads] at hs

/-- **What a gate of a program reads has a word**: the planner found one for every query of the
    polynomials. -/
theorem program_reads [Fact (Nat.Prime p)] (hp : p = frMod) {deg : Nat} {P : DProgram (Fr p)}
    (h : program cs L deg = .ok P) : ∀ g ∈ P.gates, ∀ s ∈ g.expr.reads, Known cs L s := by
  -- Strategy: read off that each polynomial was lowered, gate by gate.
  obtain ⟨gs, hgs, h⟩ := bind_ok h
  obtain ⟨n, -, h⟩ := bind_ok h
  cases h
  simp only [List.forall_mem_map]
  intro g hg
  obtain ⟨gss, h1, h2⟩ := bind_ok hgs
  cases h2
  obtain ⟨l, hl, hg⟩ := List.mem_flatten.mp hg
  obtain ⟨x, -, hx⟩ := forall₂_mem (mapM_ok h1) l hl
  obtain ⟨t, -, hx⟩ := bind_ok hx
  obtain ⟨e, -, he⟩ := forall₂_mem (mapM_ok hx) g hg
  obtain ⟨y, hy, he⟩ := bind_ok he
  cases he
  refine recognize_reads _ ?_
  cases hl' : lowerN cs L e.1 with
  | error e => rw [hl'] at hy; cases hy
  | ok z =>
      rw [hl'] at hy; cases hy
      have := (lowerN_lower hp hl').2
      clear * - this
      induction y with
      | const _ | selector _ => exact this
      | col => exact this.1
      | neg a ih => exact ih this
      | scaled a c ih => exact ⟨ih this.1, this.2⟩
      | sum a b iha ihb | prod a b iha ihb => exact ⟨iha this.1, ihb this.2⟩

end

/-! ### The plan -/

section
variable {I : GenInput} {z : QuotientSizes} {p : Plan} {d : DirectPlan}

/-- A word of `data` by the memory map of the plan. -/
theorem inData_of {a : Nat} (hm : p.layout.mainMap.ok = true) (h : InMap p.quotientMap a) :
    InData (p.placed d).A.toMainMap a := by
  obtain ⟨-, h1⟩ := (Bool.and_eq_true _ _).mp hm
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨h2, h3, h4⟩ := h
  have e1 : p.quotientMap.dataBase = p.layout.mainMap.dataBase := rfl
  have e2 : p.quotientMap.sel = p.layout.mainMap.sel := rfl
  have e3 : (p.placed d).A.toMainMap = p.layout.mainMap := rfl
  rw [e3, InData]
  omega

/-- **The program of a plan is sound**: the vectors are in order, the lengths fit, and every limb
    and every evaluation that a gate reads is a word of `data`. -/
theorem Sound.of_plan (hp : Plan.of I z = .ok p) (hd : DirectOf p d)
    (hm : p.layout.mainMap.ok = true) : Sound (p.placed d) := by
  obtain ⟨h1, -⟩ := directPlan_inv hd.plan
  have F := checked_of_plan hp
  refine ⟨clean_program h1, program_fitted h1, fun v hv i hi => ?_, fun g hg s hs => ?_⟩
  · have h2 := (QuotientPlan.program_bases h1 hv).2 i hi
    rw [F.input] at h2
    obtain ⟨a, ha⟩ := QuotientPlan.advice_read F h2
    rw [Limbs.read, QuotientPlan.addr_advice ha]
    exact inData_of hm (evalPtr?_in p ha)
  · obtain ⟨k, c, rot, w, h2, h3⟩ := (program_reads r_frMod h1 g hg s hs).addr
      (A := p.quotientMap) (P := d.program)
    have h3 : (p.placed d).addr s = w.addr := h3
    rw [h3]
    exact inData_of hm (Qvm.evalWord_in p h2)

/-- **The memory map of a plan fits the program, and the payload has its constants.** `hK`, `hrom`:
    the layout's read-only region is the payload of the key contract that the planner makes for this
    program. -/
theorem Fits.of_plan (hp : Plan.of I z = .ok p) (hd : DirectOf p d)
    (hm : p.layout.mainMap.ok = true) {L : Layout} (hL : IsMain L p.layout.mainMap) {K : KeyPlan}
    (hK : p.keyPlan (blockOf p d).code = .ok K)
    (hrom : L.rom = some ⟨"vk", "vk", (K.runtime.drop 1).toArray⟩) : Fits L (p.placed d) := by
  -- Strategy: the addresses by definition; the payload by `keyPlan_words` and `runtime_wordAt`.
  obtain ⟨h1, -⟩ := directPlan_inv hd.plan
  have F := checked_of_plan hp
  have hz := hd.sizes
  have e1 : p.quotient.powers = (p.placed d).P.m := by rw [hz]; rfl
  have e2 : p.quotient.gate = (p.placed d).areaWords := by rw [hz]; rfl
  have e3 : p.quotient.consts = (p.placed d).P.tableWords.length := by rw [hz]; rfl
  have hw : (p.placed d).A.stack =
      (p.placed d).A.numer + 32 * ((2 + p.quotient.powers) + p.quotient.gate) := rfl
  have hn : (p.placed d).A.npow = (2 + p.quotient.powers) - 2 := rfl
  obtain ⟨k1, k2, -⟩ := keyPlan_words hK
  have hpay : p.layout.payloadWords = 32 + p.quotient.consts + p.quotient.programWords +
      4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
  have hvk : (L.region "vk").words = p.layout.payloadWords := by
    rw [hL.vk]
    have : p.layout.mainMap.dataBase = p.layout.mainMap.vk + 32 * p.layout.payloadWords := rfl
    simp only [this]; omega
  refine ⟨hL, hm, rfl, ?_, rfl, by omega, by omega, inData_of hm (slot_in p .y),
    inData_of hm (slot_in p .quotientEval), by omega, fun ro hro i hi => ?_⟩
  · obtain ⟨gs, -, h2⟩ := bind_ok h1
    obtain ⟨n, -, h2⟩ := bind_ok h2
    have : (p.placed d).P.cols = selectorCols p.input.vk.cs := by
      change d.program.cols = _; rw [← Except.ok.inj h2]
    rw [this, F.input]
    change p.protocol.selectors.length = _
    rw [F.protocol]; rfl
  · rw [hrom] at hro; cases hro
    rw [Rom.wordAt_eq]
    change YulSemantics.EVM.wordFrom (K.runtime.drop 1).toArray.toList _ = _
    rw [List.toList_toArray, runtime_wordAt K (by rw [k1, List.size_toArray]; omega), k1]
    congr 1
    have hh := QuotientPlan.length_header F (blockOf p d).code.certHash
    have hc : (blockOf p d).code.consts = (p.placed d).P.tableWords.map fun c => c.val :=
      QuotientPlan.tableWordsOf_val _
    have hi' : i < ((p.placed d).P.tableWords.map fun c => c.val).length := by
      rwa [List.length_map]
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, Plan.keyWords, hc]
    simp only [List.append_assoc]
    rw [List.getElem?_append_right (by omega), hh, Nat.add_sub_cancel_left,
      List.getElem?_append_left hi', List.getElem?_eq_getElem hi', List.getElem_map]
    rfl

end

end Midfall.Proofs.Coverage.Direct
