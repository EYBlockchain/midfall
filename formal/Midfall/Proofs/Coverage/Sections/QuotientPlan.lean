import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectSizes
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Key

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan: the planner refuses no compilable quotient

## Purpose
The first half of coverage (C1) for the quotient. When the planner has the plan of a key
(`Plan.of`), and the key's quotient satisfies the condition `QuotientSupported` of its option, all
the steps that follow in `Plan.build` succeed: both compilations, the memory map, the generated
lines, the trash arguments, the certificate, and the key contract. Layer: coverage (SPEC §3, §11).

## Main definitions
None. The condition is in `Midfall/Gen/Plan/Direct/Condition.lean`: `Quotient.Compilable` for the
interpreter, `Direct.Compilable` for the direct quotient.

## Main statements
* `complete_ok`: **`Plan.complete` succeeds**, from the plan of the key on; `completeVm_ok` and
  `completeDirect_ok` for the two options.
* `build_of_plan`: `Plan.build` succeeds when there is no scalar for a fixed base.
* `compiled_total`: both compilations, and the second one has the sizes that the first one gave.

## Proof strategy
The first compilation is made with the sizes 0, so the evaluations are too low by the bytes of the
constants and of the program, `dist s`. It succeeds by `QuotientOk`, and gives the sizes `s`. The
second one is made for the plan with the sizes `s`. Its addresses are those of the first one, all
`dist s` bytes higher (`moved_resize`), so it gives the same program with moved addresses
(`quotientProgram_up`). A moved program has the same number of bytes, constants, powers and stack
words, so the test "the sizes are those of the plan" succeeds, and the regions are where the memory
map has them (`checkMap_plan`).

The direct quotient is planned twice as well. Its program contains no address, so the second run
gives the same program and the same sizes (`directPlan_total`, `directOf`), and the table of
constants fits the key's payload.

## Assumptions
The number of public inputs is below `2^256`. A supported input has at most 172.

## Not covered
That `Plan.of` succeeds, and that the last stage accepts the contracts. That `QuotientOk` is
necessary: see `Condition.lean`.

## References
`Midfall/Gen/Plan/Build.lean`; `docs/COVERAGE.md` §3; for the direct quotient PLAN §3,
decision 107, and ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Proofs.Quotient Midfall.Reference Midfall.Assumptions

/-! ### The gates before the loop and the native gates -/

section
variable {p : ℕ} {cs : ConstraintSystem (Fr p)} {deg : Nat} {W : QWords} {d : Nat}

/-- **Every inline and native gate reads bound names only**, also at the moved addresses. -/
theorem identsOf_total {P : Program p} {fs : List (Form × NExpr)} {f : Form} (hf : f ≠ .bytecode)
    (h : ∀ x ∈ fs, x.1 ≠ .bytecode →
      unbound (gateIdent x.2 .main none).res [] (gateIdent x.2 .main none).steps = none) :
    ∃ is, identsOf P (fs.map fun x => (x.1, x.2.up d)) f = .ok is := by
  refine mapM_total fun x hx => ?_
  obtain ⟨hz, hx⟩ := List.mem_filter.1 hx
  obtain ⟨y, hy, he⟩ := List.mem_map.1 (List.of_mem_zip hz).1
  have hy' := h y hy (by rw [← he] at hx; simp only [decide_eq_true_eq] at hx; rw [hx]; exact hf)
  have : unbound ((gateIdent y.2 x.2.1.target x.2.2).up d).res []
      ((gateIdent y.2 x.2.1.target x.2.2).up d).steps = none := by
    rw [← hy']; exact unbound_up _ _ _
  exact ⟨_, by rw [← he]; unfold boundIdent; rw [gateIdent_up, this]⟩

/-- The buckets of a program are the key's simple selectors. -/
theorem compile_tails {L : QLayout} {forms : List Form} {P : Program p}
    (h : compile cs deg L forms = .ok P) : P.tails.length = (selectorCols cs).length := by
  obtain ⟨n, code, C, -⟩ := compiled h
  rw [C.tail, tails, List.length_map, List.length_range]

end

/-! ### The first compilation -/

/-- **The sizes of the quotient**, from the key alone, and what they are the sizes of. -/
theorem quotientSizes_total {I : GenInput} {p : Plan} {q : QuotientSizes} (h : Checked I q p)
    (hQ : QuotientOk I.vk.cs I.vk.csDegree p.qWords) :
    ∃ P fs prog perm ls s, quotientProgram I.vk.cs I.vk.csDegree p.qWords = .ok (P, fs) ∧
      quotientSizes I.vk.cs I.vk.csDegree p.qWords = .ok s ∧ s = sizesOf P perm ls ∧
      toQL P.code = some prog ∧
      fs = (formsFor I.vk.cs p.qWords).zip (listOf (gateExprs I.vk.cs p.qWords)) ∧
      perm.vals.length = I.vk.cs.permutation.columns.size ∧
      perm.zs.length = (I.vk.cs.permutation.columns.size + (I.vk.csDegree - 2) - 1) /
        (I.vk.csDegree - 2) ∧
      ls.map (fun l => l.chunks.map List.length) =
        I.vk.cs.lookups.toList.map (chunkSizes I.vk.csDegree) := by
  have hr : r < 2 ^ 256 := by norm_num [r, BLS12_381.scalarFieldSize]
  obtain ⟨P, fs, prog, h1, h2, h3⟩ := quotientProgram_total hr hQ fun a ha => by
    obtain ⟨x, hx, ha⟩ := List.mem_flatMap.1 ha
    cases he : gateExprs I.vk.cs p.qWords with
    | error e => rw [he] at hx; cases hx
    | ok es =>
      rw [he] at hx
      obtain ⟨e, -, hl⟩ := mem_result (mapM_ok he) x hx
      cases hl' : lowerN I.vk.cs p.qWords.toQLayout e with
      | error e => rw [hl'] at hl; cases hl
      | ok y => rw [hl'] at hl; cases hl; exact low_plan hl' a ha
  have hW : WordCounts I.vk.cs I.vk.csDegree p.qWords := wordCounts_plan h p.quotient
  obtain ⟨perm, h4⟩ := permPlan_total (degree_gt hQ.compiles) hW hQ.lowered
  obtain ⟨ls, h7⟩ := lookupPlans_total hW hQ.lowered h.chunks
  obtain ⟨h5, h6⟩ := permPlan_len h4
  have h8 := lookupPlans_len h7
  refine ⟨P, fs, prog, perm, ls, sizesOf P perm ls, h1, ?_, rfl, h2, h3, h5, h6, h8⟩
  unfold quotientSizes
  simp only [h1, h4, h7, bind, Except.bind]

/-! ### The second compilation -/

/-- **Both compilations succeed, and the second one has the sizes that the first one gave.** The
    result is the plan with these sizes `s` and the quotient `q`, whose program has `s.consts`
    constants and `s.len` bytes, whose certificate hash is a word, and whose instructions are all
    those of the interpreter. -/
theorem compiled_total (H : Hash) {I : GenInput} {p : Plan} (h : Checked I ⟨0, 0, 0, 0, 0⟩ p)
    (hQ : QuotientOk I.vk.cs I.vk.csDegree p.qWords) :
    ∃ s q prog, p.compiled H = .ok (resize p s, q) ∧ q.program.consts.length = s.consts ∧
      q.program.bytes.length = s.len ∧ q.certHash < 2 ^ 256 ∧
      toQL q.program.code = some prog := by
  -- Strategy: the first compilation gives the sizes `s`; the second one, at the addresses of the
  -- plan with these sizes, gives the program moved by `dist s`, which has the sizes `s` again.
  obtain ⟨P, fs, prog, perm, ls, s, hP, hs, hsz, hq, hfs, v1, v2, v3⟩ := quotientSizes_total h hQ
  have hmv := moved_resize h.quotient s
  have hgr : growth I.vk.cs I.vk.csDegree p.qWords = dist s := by rw [growth, hs]; rfl
  have hP' := quotientProgram_up hmv hP fun es he a ha => by
    rw [← hgr]; exact hQ.range a (by rw [he]; exact ha)
  have ht : P.tails.length = (selectorCols I.vk.cs).length := by
    obtain ⟨es, -, hP⟩ := bind_ok hP
    obtain ⟨⟨⟩, -, hP⟩ := bind_ok hP
    obtain ⟨gs, -, hP⟩ := bind_ok hP
    obtain ⟨ns, -, hP⟩ := bind_ok hP
    obtain ⟨P', hc, hP⟩ := bind_ok hP
    cases hP; exact compile_tails hc
  -- The three other families at the moved addresses.
  have hL' : Lowered I.vk.cs I.vk.csDegree (resize p s).qWords.toQLayout := hQ.lowered.up hmv
  have hW' := wordCounts_plan h s
  have hd := degree_gt hQ.compiles
  obtain ⟨c, hc, hcl⟩ := certificateHash_total H (P.up (dist s))
    ((fs.map fun x => (x.1, x.2.up (dist s))).map (·.1)) hd hW' hL' h.chunks (counts_ok hQ.compiles)
  obtain ⟨perm', w1⟩ := permPlan_total hd hW' hL'
  obtain ⟨ls', w4⟩ := lookupPlans_total hW' hL' h.chunks
  obtain ⟨w2, w3⟩ := permPlan_len w1
  have w5 := lookupPlans_len w4
  obtain ⟨ts, w6⟩ := trashTerms_total hW' hL'
  -- The sizes are the same.
  have hlen : (P.up (dist s)).bytes.length = P.bytes.length := length_encodeC_up P.code
  have hsz' : sizesOf (P.up (dist s)) perm' ls' = s := by
    have h1 : sizesOf (P.up (dist s)) perm' ls' =
        ⟨P.consts.length, (P.up (dist s)).bytes.length, powerWords P.maxPower,
          max P.maxStack (scratchWords perm' ls'), 0⟩ := rfl
    rw [h1, hlen, scratchWords_eq (w2.trans v1.symm) (w3.trans v2.symm) (w5.trans v3.symm)]
    exact hsz.symm
  -- The regions and the generated lines.
  have hmap := checkMap_plan h (P := P.up (dist s)) (s := s) c ht
    (by rw [hsz]; rfl) (by rw [hlen, hsz]; rfl) (by rw [hsz]; rfl) (by rw [hsz]; rfl)
  have hnames : ∀ x ∈ fs, x.1 ≠ .bytecode →
      unbound (gateIdent x.2 .main none).res [] (gateIdent x.2 .main none).steps = none :=
    fun x hx => hQ.names x (by rw [← hfs]; exact hx)
  obtain ⟨is, n1⟩ := identsOf_total (P := P.up (dist s)) (d := dist s) (f := .inline)
    (by decide) hnames
  obtain ⟨ns, n2⟩ := identsOf_total (P := P.up (dist s)) (d := dist s) (f := .native)
    (by decide) hnames
  obtain ⟨Q, hQ1, hQ2⟩ : ∃ Q, quotientParts I.vk.cs I.vk.csDegree (resize p s).qWords
      (resize p s).quotientMap ((resize p s).keyRest c)
      (P.up (dist s), fs.map fun x => (x.1, x.2.up (dist s))) = .ok Q ∧
      Q.program = P.up (dist s) := by
    unfold quotientParts
    simp only [w1, w4, w6, hsz', hmap, n1, n2, bind, Except.bind]
    exact ⟨_, rfl, rfl⟩
  have hin : (resize p s).input = I := h.input
  have e1 : p.withSizes = .ok (resize p s) := by
    unfold Plan.withSizes; rw [h.input]; simp only [hs, bind, Except.bind]; rw [← h.input]; rfl
  have e2 : (resize p s).compile H = .ok { Q with certHash := c } := by
    unfold Plan.compile; rw [hin]; simp only [hP', hc, hQ1, bind, Except.bind]
  refine ⟨s, { Q with certHash := c }, prog.map (QInstr.up (dist s)), ?_, ?_, ?_, hcl, ?_⟩
  · unfold Plan.compiled; simp only [e1, e2, bind, Except.bind]
  · rw [hQ2, hsz]; rfl
  · rw [hQ2, hlen, hsz]; rfl
  · rw [hQ2]; exact toQL_up hq

/-! ### The contracts -/

/-- **With the interpreter, the planner refuses no compilable quotient** from the plan of a key on.
    `H` is the hash of the certificate; it is arbitrary. -/
theorem completeVm_ok (H : Hash) {I : GenInput} {p : Plan} (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p)
    (hni : I.ni < 2 ^ 256) (hC : Compilable I) :
    ∃ R, p.completeVm H = .ok R := by
  have h := checked_of_plan hp
  obtain ⟨s, q, prog, h1, h2, h3, h4, h5⟩ := compiled_total H h (hC p hp)
  have hs : Checked I s (resize p s) := checked_of_plan (plan_sizes hp s)
  obtain ⟨K, hK⟩ := keyPlan_total hs hni (c := q.code)
    (by rw [CompiledQuotient.code, List.length_map, h2])
    (by rw [← h3]; exact List.size_toArray)
    (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact x.isLt) h4
  have hb : ∃ b, q.block = .ok b := by
    unfold QuotientParts.block baseProg; rw [h5]; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hb
  unfold Plan.completeVm
  simp only [h1, hb, bind, Except.bind, Except.mapError]
  unfold Plan.contracts
  simp only [hK, bind, Except.bind]
  exact ⟨_, rfl⟩

/-- **With the direct quotient, the planner refuses no key whose gates, lookups and trash arguments
    can be read**, from the plan of the key on.

    The steps: the first run of the compiler gives sizes; the second one, for the plan with these
    sizes, succeeds with the same program; so the key contract gets as many words as its memory map
    has. No certificate is hashed, so `H` is only the hash of the key contract's code. -/
theorem completeDirect_ok (H : Hash) {I : GenInput} {p : Plan}
    (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p) (hni : I.ni < 2 ^ 256) (hC : Direct.Compilable I) :
    ∃ R, p.completeDirect H = .ok R := by
  have h := checked_of_plan hp
  obtain ⟨d, h1, h2⟩ := directPlan_total h (hC p hp)
  obtain ⟨d', h3, -⟩ := h2 (Direct.directSizes (p.placed d) d.perm d.lookups)
  have hz := (directOf h h1 h3).sizes
  have hs := checked_of_plan (plan_sizes hp (Direct.directSizes (p.placed d) d.perm d.lookups))
  have hw := tableWordsOf_val
    ((resize p (Direct.directSizes (p.placed d) d.perm d.lookups)).placed d')
  obtain ⟨K, hK⟩ := keyPlan_total hs hni (c := (blockOf (resize p _) d').code)
    (by
      change ((Direct.tableWordsOf _).map (·.val)).length = _
      rw [hw, List.length_map]
      exact (congrArg QuotientSizes.consts hz).symm)
    rfl
    (by
      intro w hw'
      change w ∈ (Direct.tableWordsOf _).map (·.val) at hw'
      rw [hw] at hw'
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw'
      exact (ZMod.val_lt x).trans (by norm_num [r, BLS12_381.scalarFieldSize]))
    (Nat.two_pow_pos 256)
  unfold resize at h3 hK
  unfold Plan.completeDirect
  simp only [h1, h3, bind, Except.bind, Except.mapError]
  unfold Plan.contracts
  simp only [hK, bind, Except.bind]
  exact ⟨_, rfl⟩

/-- **From the plan of a key on, the planner refuses no supported quotient**, for the option of the
    input. `H` is an arbitrary hash. -/
theorem complete_ok (H : Hash) {I : GenInput} {p : Plan} (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p)
    (hni : I.ni < 2 ^ 256) (hC : QuotientSupported I) : ∃ R, p.complete H = .ok R := by
  unfold Plan.complete
  unfold QuotientSupported at hC
  rw [plan_input hp]
  cases hl : I.render.quotientLowering with
  | vm => rw [hl] at hC; exact completeVm_ok H hp hni hC
  | direct => rw [hl] at hC; exact completeDirect_ok H hp hni hC

/-- **`Plan.build` succeeds** when the key has a plan, no public input is a scalar for a fixed base,
    and the quotient is compilable. -/
theorem build_of_plan (H : Hash) {I : GenInput} {p : Plan} (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p)
    (hT : ∀ enc ∈ I.config.accumulator, I.ni = enc.offset + accPayloadWords enc.kind)
    (hni : I.ni < 2 ^ 256) (hC : QuotientSupported I) : ∃ R, Plan.build H I = .ok R := by
  have ht : p.accTail = 0 := by
    have hi : p.input = I := plan_input hp
    unfold Plan.accTail Plan.ni
    rw [hi]
    cases ha : I.config.accumulator with
    | none => rfl
    | some e =>
      have := hT e ha
      change I.config.numInstances - _ = 0
      have h' : I.ni = I.config.numInstances := rfl
      omega
  obtain ⟨R, hR⟩ := complete_ok H hp hni hC
  refine ⟨R, ?_⟩
  unfold Plan.build
  simp only [hp, Except.mapError, bind, Except.bind, ht, ne_eq, not_true_eq_false, ite_false]
  exact hR

end Midfall.Proofs.Coverage.QuotientPlan
