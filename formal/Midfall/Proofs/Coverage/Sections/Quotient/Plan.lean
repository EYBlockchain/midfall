import Midfall.Proofs.Coverage.Sections.Quotient.PlanProgram
import Midfall.Proofs.Coverage.Sections.Quotient.PlanFamilies
import Midfall.Proofs.Coverage.Sections.Quotient.PlanRom

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Plan: the planner's quotient satisfies `QuotFacts`

## Purpose
The triple of the quotient block (`quot_ok`) takes facts about the record that the block is printed
from. This file proves them for every record that the planner makes. Layer: coverage (SPEC §3, §11).

## Main definitions
* `Parted p cH q P gs perm ls ts inl nat`: **the steps by which the planner made the quotient `q`.**

## Main statements
* `compile_parted`: a successful `Plan.compile` has these steps.
* `Parted.parts`: **the generated parts are made from well-formed records** (`PartsWf`).
* `QuotFacts.of_plan`: **the facts hold for a plan.**
* `commitment_of_plan`: something follows the program in the key's payload.

## Proof strategy
The steps of the planner are taken apart once (`compile_parted`). Then each fact is one of the
results of the other files of this folder: the gates (`PlanGates`), the addresses (`PlanWords`), the
program (`PlanProgram`), the permutation (`PlanPerm`), the lookups and the trash arguments
(`PlanFamilies`), the payload (`PlanRom`).

A helper that a part calls is in the contract because `helpersOf` looks at the names that all parts
call, and the part is one of them.

## Assumptions
Memory ends below `2^32` (`Sized.top`).

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Build.lean`, `Midfall/Gen/Plan/Quotient/Parts.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Assumptions
open Midfall.Proofs.Coverage.QuotientPlan (size_keyRest)

/-- **The steps of `Plan.compile`**, for the plan `p` and the hash `cH`: the program `P` and the
    gates `gs`; the records of the permutation, the lookups and the trash arguments; the test of
    the memory map; the gates printed before the loop and the native ones. -/
structure Parted (p : Plan) (cH : Nat) (q : QuotientParts r) (P : Program r)
    (gs : List (Form × NExpr)) (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash)
    (inl nat : List QIdent) : Prop where
  /-- The program. -/
  made : Made p.input.vk.cs p.input.vk.csDegree p.qWords P gs
  /-- The permutation argument. -/
  permOk : permPlan p.input.vk.cs p.input.vk.csDegree p.qWords = .ok perm
  /-- The lookups. -/
  lookupOk : lookupPlans p.input.vk.cs p.input.vk.csDegree p.qWords = .ok ls
  /-- The trash arguments. -/
  trashOk : trashTerms p.input.vk.cs p.qWords = .ok ts
  /-- The memory map. -/
  map : checkMap (interpCfg P p.quotientMap (p.keyRest cH)) P.bytes.length (sizesOf P perm ls)
    p.quotientMap = .ok ()
  /-- The gates before the loop. -/
  inline : identsOf P gs .inline = .ok inl
  /-- The native gates. -/
  native : identsOf P gs .native = .ok nat
  /-- The result. -/
  result : q = { program := P, cfg := interpCfg P p.quotientMap (p.keyRest cH)
                 parts := partsOf p.quotientMap inl nat perm ls ts P.tails
                 helpers := helpersOf (QParts.lines
                   (partsOf p.quotientMap inl nat perm ls ts P.tails) P.natives) }

/-- **A quotient that the planner compiled was made by these steps.** -/
theorem compile_parted {H : Hash} {p : Plan} {q : CompiledQuotient} (h : p.compile H = .ok q) :
    ∃ P gs perm ls ts inl nat, Parted p q.certHash q.toQuotientParts P gs perm ls ts inl nat := by
  obtain ⟨⟨P, gs⟩, hc, h⟩ := bind_ok h
  obtain ⟨cH, -, h⟩ := bind_ok h
  obtain ⟨q', hq, h⟩ := bind_ok h
  cases h
  obtain ⟨perm, h1, hq⟩ := bind_ok hq
  obtain ⟨ls, h2, hq⟩ := bind_ok hq
  obtain ⟨ts, h3, hq⟩ := bind_ok hq
  obtain ⟨⟨⟩, h4, hq⟩ := bind_ok hq
  obtain ⟨inl, h5, hq⟩ := bind_ok hq
  obtain ⟨nat, h6, hq⟩ := bind_ok hq
  cases hq
  exact ⟨P, gs, perm, ls, ts, inl, nat, ⟨quotientProgram_made hc, h1, h2, h3, h4, h5, h6, rfl⟩⟩

section
variable {I : GenInput} {s : QuotientSizes} {p : Plan} {cH : Nat} {q : QuotientParts r}
  {P : Program r} {gs : List (Form × NExpr)} {perm : PermPlan} {ls : List LookupPlan}
  {ts : List QTrash} {inl nat : List QIdent}

/-- **The regions are where the interpreter has them, and its stack has room** for the tables of the
    permutation argument, if there is one, and of the lookups. -/
theorem Parted.fits (hg : p.quotient.gate = 0) (h : Parted p cH q P gs perm ls ts inl nat)
    {prog : List QInstr} (hq : toQL P.code = some prog) :
    MapFits q.cfg prog p.quotientMap.toMainMap ∧
      (perm.vals.isEmpty = false → perm.scratchWords ≤ q.cfg.nstack) ∧
      lookupScratchWords ls ≤ q.cfg.nstack := by
  have hlen : P.bytes.length = qlen prog := by
    rw [qlen, Midfall.Proofs.Quotient.toQL_encode hq]; rfl
  obtain ⟨h1, h2⟩ := checkMap_ok h.map hlen
  have h3 : max P.maxStack (scratchWords perm ls) = (sizesOf P perm ls).stack := rfl
  have h4 : q.cfg.nstack = (p.quotientMap.top - p.quotientMap.stack) / 32 := by rw [h.result]; rfl
  have h5 : (p.quotientMap.stack + 192 ≤ p.quotientMap.top) := stack_top hg
  refine ⟨by rw [h.result]; exact h1, fun h0 => ?_, ?_⟩
  · have h6 : perm.scratchWords ≤ scratchWords perm ls := by
      simp only [scratchWords, h0, Bool.false_eq_true, ite_false]; omega
    omega
  · cases ls with
    | nil => have h6 : lookupScratchWords [] = 3 := by decide
             omega
    | cons l ls =>
      have h6 : lookupScratchWords (l :: ls) ≤ scratchWords perm (l :: ls) := by
        simp only [scratchWords, List.isEmpty_cons, Bool.false_eq_true, ite_false]; omega
      omega

/-- A helper that a line of some part calls is among the contract's. -/
theorem Parted.helper (h : Parted p cH q P gs perm ls ts inl nat) {c : List PCode}
    (hc : ∀ x ∈ c, x ∈ QParts.lines q.parts P.natives) :
    ∀ f ∈ optHelpers, f.name ∈ callsL c → f ∈ q.helpers := by
  intro f hf hn
  have h1 : q.helpers = helpersOf (QParts.lines q.parts P.natives) := by rw [h.result]
  rw [h1]
  exact mem_helpersOf hf (callsL_sub hc hn)

/-- **A gate printed as Yul is well formed**, with the contract's helpers. -/
theorem Parted.ident (hg : p.quotient.gate = 0) (h : Parted p cH q P gs perm ls ts inl nat)
    {prog : List QInstr} (hq : toQL P.code = some prog) {f : Form} {is : List QIdent}
    (hi : identsOf P gs f = .ok is)
    {i : QIdent} (hm : i ∈ is)
    (hc : ∀ x ∈ identPC p.quotientMap.toMainMap i, x ∈ QParts.lines q.parts P.natives) :
    IdentWf q.cfg prog q.helpers i := by
  obtain ⟨g, -, e, -, x, t, gap, h1, h2, h3⟩ := h.made.ident_from hi i hm
  have hc1 : q.cfg.nsel = P.tails.length ∧ q.cfg.npow = powerWords P.maxPower := by
    rw [h.result]; exact ⟨rfl, rfl⟩
  exact ident_wf (namesFit_plan (h.fits hg hq).1.data p.input.vk.cs) (all_plan r_frMod h1) h2
    (fun s hs => by rw [hc1.1, hc1.2]; exact h3 s hs) p.quotientMap.toMainMap (h.helper hc)

/-- **The generated parts are made from well-formed records.** Hypotheses: `hp`: the plan's facts.
    `hg`: no scratch is set aside for the gates of the direct quotient.
    `h`: the planner's steps. `hq`: the interpreter has every instruction. `htop`: memory ends below
    `2^32`. -/
theorem Parted.parts (hp : Checked I s p) (hg : p.quotient.gate = 0)
    (h : Parted p cH q P gs perm ls ts inl nat)
    {prog : List QInstr} (hq : toQL P.code = some prog) (htop : p.layout.traceMptr < 2 ^ 32) :
    PartsWf q.cfg prog p.layout.mainMap q.helpers q.parts := by
  -- Strategy: field by field; a family without code has nothing to prove.
  obtain ⟨hm, hr1, hr2⟩ := h.fits hg hq
  have hpos : 0 < p.layout.commitmentG1s := by
    have hperm := h.permOk
    obtain ⟨vals, -, hperm⟩ := bind_ok hperm
    dsimp only at hperm
    split at hperm; · cases hperm
    next h0 => rw [hp.input] at h0; exact coms_pos hp (by omega)
  have hperm := h.permOk
  rw [hp.input] at hperm
  have e : q.parts = partsOf p.quotientMap inl nat perm ls ts P.tails := by rw [h.result]
  have ei : q.parts.inline = inl.flatMap (identPC p.layout.mainMap) := by rw [e]; rfl
  have ek : ∀ k, q.parts.native (.ident k) =
      ((nat[k]?).map (identPC p.layout.mainMap)).getD [] := fun k => by rw [e]; rfl
  have hd := hm.data
  have hG : p.quotientMap.toNativePlan.fold = .horner := rfl
  have el : q.parts.native .lookup = lookupBodyPC p.quotientMap.toNativePlan ls := by rw [e]; rfl
  have ep : q.parts.native .perm =
      if perm.vals.isEmpty then [] else permBodyPC p.quotientMap.toNativePlan perm := by rw [e]; rfl
  have et : q.parts.trash = if ts.isEmpty then [] else
      [trashPC p.layout.mainMap .horner p.quotientMap.tau ts] := by rw [e]; rfl
  have hn : q.cfg.nident = P.natives ∧ q.cfg.nsel = P.tails.length ∧
      q.cfg.npow = powerWords P.maxPower := by rw [h.result]; exact ⟨rfl, rfl, rfl⟩
  constructor
  · refine ⟨inl, ei, fun i hi => h.ident hg hq h.inline hi fun x hx => ?_⟩
    simp only [QParts.lines, List.mem_append]
    exact .inl (.inl (.inl (.inl (by rw [ei]; exact List.mem_flatMap.2 ⟨i, hi, hx⟩))))
  · intro k hk
    rw [hn.1] at hk
    have hk' : k < nat.length := by rw [h.made.natives h.native]; exact hk
    have e1 : q.parts.native (.ident k) = identPC p.layout.mainMap nat[k] := by
      rw [ek, List.getElem?_eq_getElem hk']; rfl
    refine ⟨nat[k], e1, h.ident hg hq h.native (List.getElem_mem hk') fun x hx => ?_⟩
    simp only [QParts.lines, List.mem_append]
    exact .inl (.inr (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by rw [e1]; exact hx⟩))
  · rw [ep]
    split
    · exact .inl rfl
    · next h0 =>
      exact .inr ⟨_, perm, rfl, hG, namedWf_plan hd,
        permWf_plan hp hperm hd (hr1 (Bool.eq_false_iff.2 h0)) htop, rfl⟩
  · refine ⟨_, ls, rfl, hG, namedWf_plan hd, lookupsWf_plan hpos h.lookupOk hd hr2, el,
      h.helper (fun x hx => ?_) qPow5PF List.mem_cons_self⟩
    simp only [QParts.lines, List.mem_append]
    exact .inl (.inl (.inr (by rw [el]; exact hx)))
  · rw [et]
    split
    · exact .inl rfl
    · next h0 =>
      refine .inr ⟨_, ts, rfl, (slot_in p .trash).dataAt hd,
        TrashWf.of_calls (trashWf_plan hpos h.trashOk hd) (m := p.layout.mainMap) (G := .horner)
          (tau := p.quotientMap.tau) (h.helper (fun x hx => ?_) qPow5PF List.mem_cons_self)⟩
      simp only [QParts.lines, List.mem_append]
      refine .inr ?_
      rw [et, ite_eq_right h0]; exact hx
  · intro t ht
    have e1 : q.parts.tails = P.tails.zipIdx.filterMap
        fun t => if t.1 = 0 then none else some ⟨t.2, t.1⟩ := by rw [e]; rfl
    rw [e1] at ht
    obtain ⟨⟨w, i⟩, hw, h1⟩ := List.mem_filterMap.1 ht
    split at h1 <;> cases h1
    next h0 =>
    obtain ⟨h2, h3⟩ := List.mem_zipIdx' hw
    rw [hn.2.1, hn.2.2]
    exact ⟨h2, Nat.one_le_iff_ne_zero.2 h0, h.made.tail (h3 ▸ List.getElem_mem h2) h0⟩
  · have : q.parts.quotEval = p.quotientMap.quotEval := by rw [e]; rfl
    rw [this]
    exact (slot_in p .quotientEval).dataAt hm.data

end

end Midfall.Proofs.Coverage.Qvm

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Assumptions Midfall.Proofs.Coverage.Qvm

/-- The key's payload after the program has 128 bytes for each commitment. -/
theorem tail_size {I : GenInput} {s : QuotientSizes} {p : Plan}
    (F : Checked I s p) (cH : Nat) : (p.keyRest cH).tail.size =
      128 * (I.vk.fixedCommitments.size + I.vk.permutation.commitments.size) := by
  have h1 : p.protocol.fixedColumns = I.vk.fixedCommitments.size := by
    rw [F.key.fixed, F.protocol]; rfl
  have h2 : p.protocol.permColumns = I.vk.permutation.commitments.size := by
    rw [F.counts.2.1, F.protocol]; rfl
  rw [QuotientPlan.size_keyRest F, h1, h2]

/-- **A key with a plan has a commitment**, of a fixed column or of a column in the permutation
    argument: the planner refuses a key without one (`keyChecks`). So a word follows the program in
    the key's payload, which `Qvm.wf` asks for. -/
theorem commitment_of_plan {I : GenInput} {s : QuotientSizes} {p : Plan}
    (F : Checked I s p) :
    0 < I.vk.fixedCommitments.size + I.vk.permutation.commitments.size := by
  rw [← Array.size_append]
  exact F.key.commitment

/-- **The interpreter's plan sets no scratch aside for the gates**: that number is for the direct
    quotient. It is the hypothesis `hg` of `QuotFacts.of_plan`. -/
theorem gate_withSizes {p₀ p : Plan} (h : p₀.withSizes = .ok p) : p.quotient.gate = 0 := by
  obtain ⟨s, hs, h⟩ := bind_ok h
  cases h
  obtain ⟨⟨P, gs⟩, -, hs⟩ := bind_ok hs
  obtain ⟨perm, -, hs⟩ := bind_ok hs
  obtain ⟨ls, -, hs⟩ := bind_ok hs
  cases hs
  rfl

/-- **The facts of the quotient block hold for a plan.** Reading guide:
    * `hp`: `p` is the plan of the input `I`, with the quotient's sizes `s`.
    * `hq`, `hb`: `q` is its compiled quotient and `b` the block's record.
    * `hK`, `hrom`: `K` is the plan's key contract, with the constants and the program of `q`, and
      the layout's read-only region is its payload.
    * `hg`: no word of the scratch is set aside for the gates of the direct quotient: the sizes are
      those of the interpreter (`gate_withSizes`).
    * `htop`: memory ends below `2^32` (`Sized.top`).
    * It does not say that the planner succeeds. -/
theorem QuotFacts.of_plan {I : GenInput} {s : QuotientSizes} {p : Plan}
    (hp : Plan.of I s = .ok p) (hg : p.quotient.gate = 0) {H : Hash} {q : CompiledQuotient}
    (hq : p.compile H = .ok q) {b : QuotientBlock} (hb : q.block = .ok b) {K : KeyPlan}
    (hK : p.keyPlan q.code = .ok K) {L : Layout}
    (hrom : L.rom = some ⟨"vk", "vk", (K.runtime.drop 1).toArray⟩)
    (htop : p.layout.traceMptr < 2 ^ 32) : QuotFacts L p.layout.mainMap b := by
  -- Strategy: take the planner's steps apart; the parts by `Parted.parts`, the program by
  -- `Made.wf`, the payload by `rom_plan`, the sizes from the test of the map.
  have F := checked_of_plan hp
  have hcom := commitment_of_plan F
  obtain ⟨P, gs, perm, ls, ts, inl, nat, h⟩ := compile_parted hq
  obtain ⟨prog, hprog, hb⟩ := bind_ok hb
  cases hb
  have eP : q.program = P := by rw [h.result]
  have ec : q.cfg = interpCfg P p.quotientMap (p.keyRest q.certHash) := by rw [h.result]
  have hQ : toQL P.code = some prog := by
    rw [eP] at hprog
    unfold baseProg at hprog
    split at hprog <;> cases hprog
    assumption
  obtain ⟨hm, -, -⟩ := h.fits hg hQ
  have hst := stack_top hg
  have hsz := tail_size F q.certHash
  have hst' : p.quotientMap.stack + 192 ≤ p.quotientMap.top := hst
  have hw : Qvm.wf q.cfg prog = true := by
    rw [ec]
    exact h.made.wf (by decide) hQ h.map (places_plan p) (slot_in p .y) (by omega) htop (by omega)
      (by omega)
  have hsel : q.cfg.nsel = p.layout.mainMap.nsel := by
    have h1 : q.cfg.nsel = P.tails.length := by rw [ec]; rfl
    have h2 : p.layout.mainMap.nsel = p.protocol.selectors.length := rfl
    rw [h1, h2, h.made.buckets, F.input, F.protocol]; rfl
  have hpow : q.cfg.npow = p.layout.mainMap.npow := by
    have h1 : q.cfg.stackAddr (qlen prog) = q.cfg.spowAddr (qlen prog) + 32 * q.cfg.npow := rfl
    have h2 : p.layout.mainMap.stack =
        p.layout.mainMap.numer + 32 * (p.layout.quotientStateWords + p.quotient.gate) := rfl
    have h3 : p.layout.mainMap.spow = p.layout.mainMap.numer + 64 := rfl
    have h4 : p.layout.mainMap.npow = p.layout.quotientStateWords - 2 := rfl
    have h5 : p.layout.mainMap.stack = _ := hm.stack
    have h6 : p.layout.mainMap.spow = _ := hm.spow
    have h7 : p.layout.quotientStateWords = 2 + p.quotient.powers := rfl
    omega
  have hstack : q.cfg.nstack = (p.layout.mainMap.top - p.layout.mainMap.stack) / 32 := by
    rw [ec]; rfl
  exact {
    wf := hw
    sel := ⟨hsel, hpow⟩
    map := hm
    room := ⟨by rw [ec]; rfl, by rw [ec]; rfl, hstack⟩
    stack := by change 0 < q.cfg.nstack; omega
    powers := fun h0 => by
      have h1 : P.tails.length = 0 := by rw [ec] at h0; exact h0
      have h2 : q.cfg.npow = powerWords P.maxPower := by rw [ec]; rfl
      change q.cfg.npow ≤ 1
      rw [h2, h.made.powers h1]
      exact Nat.zero_le _
    rom := fun ro hro => by
      rw [hrom] at hro; cases hro
      rw [CompiledQuotient.code, eP] at hK
      change (K.runtime.drop 1).toArray.toList = q.cfg.romBytes prog
      rw [ec]
      exact rom_plan F hQ hK
    parts := h.parts F hg hQ htop }

end Midfall.Proofs.Coverage
