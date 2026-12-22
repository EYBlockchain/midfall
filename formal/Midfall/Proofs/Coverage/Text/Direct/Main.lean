import Midfall.Proofs.Coverage.Text.Direct.Section
import Midfall.Proofs.Coverage.Text.Values
import Midfall.Proofs.Coverage.Text.Section
import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectSizes

/-!
# Midfall.Proofs.Coverage.Text.Direct.Main: what the verifier's text needs of the direct quotient

## Purpose
Collects the facts about the text of the direct quotient in the form in which the proof about the
whole contract takes them. Layer: coverage (SPEC §3).

## Main statements
* `constants_ok`: **the constants can be declared** after those of the other sections.
* `familyPF_text`: a family's function can be printed, if its body can.
* `early_text`: the comments between the functions are harmless.
* `entries_tab`: **the contract's table of constants has every name of the direct quotient.**
* `block_text`: the functions and the section can be printed, if the families' bodies can.
* `direct_text`: **the direct quotient of every plan can be printed and read back.**

## Proof strategy
The facts about names are in `Table.lean`, those about the code in `Tree.lean` and `Section.lean`.
A name of the direct quotient is of a kind from 1 to 9, and every name of the other sections is of
kind 0.

## Assumptions
None: the program of every plan is clean (`clean_program`).

## Not covered
That solc reads the text as the reader does (`Midfall/Spec/Text.lean`).

## References
PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen Midfall.Gen.Direct Midfall.Gen.Quotient
open Midfall.Spec.Text Midfall.Proofs

section
variable {p : ℕ} {D : Placed p} {T : Table}

/-! ### The constants -/

/-- A constant is an entry of one of the nine parts. -/
theorem mem_constants {c : SolConst} (h : c ∈ constants D) :
    ∃ l ∈ nameParts D, (c.name, c.val) ∈ l.2 := by
  simp only [constants, List.mem_map] at h
  obtain ⟨n, hn, rfl⟩ := h
  have : (n.name, n.val) ∈ (nameParts D).flatMap (·.2) := by
    rw [nameParts_flat]; exact List.mem_map_of_mem hn
  simpa only [List.mem_flatMap] using this

/-- An entry of one of the nine parts is a constant. -/
theorem mem_entries {l : Nat × List (String × Nat)} (hl : l ∈ nameParts D) {a : String × Nat}
    (ha : a ∈ l.2) : a ∈ (constants D).map fun c => (c.name, c.val) := by
  have : a ∈ (nameParts D).flatMap (·.2) := List.mem_flatMap.2 ⟨l, hl, ha⟩
  rw [nameParts_flat] at this
  rw [constants, List.map_map]; exact this

/-- **No constant of the direct quotient has the name of a constant or a variable of another
    section.** -/
theorem constants_other {c : SolConst} (h : c ∈ constants D) {x : String} (hx : otherOk x = true) :
    c.name ≠ x := by
  rintro rfl
  obtain ⟨l, hl, ha⟩ := mem_constants h
  have h1 := nameParts_kind l hl _ ha
  have h2 : kindOf c.name.toList = 0 := by simpa [otherOk] using hx
  have h3 : ∀ k ∈ (nameParts D).map (·.1), k ≠ 0 :=
    show ∀ k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9], k ≠ 0 by decide
  exact h3 l.1 (List.mem_map_of_mem hl) (h1 ▸ h2)

/-- **The constants of the direct quotient can be declared** after those of the other sections: each
    line reads back; each name is an identifier that starts with a capital; none is the variable
    `Q_EVAL_CPTR` of the opening or a constant of another section; none is declared twice. -/
theorem constants_ok [NeZero p] (h : Clean D.P) :
    (∀ c ∈ constants D, constOk c = true) ∧ (∀ c ∈ constants D, capOk c.name = true) ∧
    (∀ c ∈ constants D, c.name ≠ "Q_EVAL_CPTR") ∧
    (∀ c ∈ constants D, ∀ m code cert, c.name ∉ (declared m code cert).map (·.1)) ∧
    ((constants D).map (·.name)).Nodup := by
  refine ⟨constOk_constants, fun c hc => ?_, fun c hc => ?_, fun c hc m code cert hm => ?_, ?_⟩
  · obtain ⟨l, hl, ha⟩ := mem_constants hc
    exact nameParts_cap l hl _ ha
  · exact constants_other hc (by simp only [otherLit])
  · obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
    exact constants_other hc (otherOk_declared m code cert q hq) he.symm
  · rw [constants, List.map_map]; exact named_nodup h

/-! ### The families' functions and the comments -/

/-- **A family's function can be printed**, if its name is one and its body can be printed. -/
theorem familyPF_text (hT : Entries T D) {name : String} {notes : List String}
    {body : List PCode} (hn : varOk name = true) (ht : ∀ s ∈ notes, noteOk s = true)
    (hb : okL T true body = true) : fnOk T (familyPF name notes body) = true := by
  have ht' : ((notes.map Trivia.comment).all (triviaOk true)) = true := by
    simpa only [List.all_map, List.all_eq_true, Function.comp, text_ok] using ht
  simp only [familyPF, text_ok, ht', hT.var _ hn, hT.var "r" (by simp only [text_ok]), hb,
    leave_text hT (what := "family") (by simp only [text_ok])]

/-- The comment before a family's function is harmless. -/
theorem familyNote_text (a n : Nat) {what emitter : String} (h1 : plain what = true)
    (h2 : plain emitter = true) : ∀ s ∈ familyNote D a n what emitter, noteOk s = true := by
  simp only [familyNote, List.forall_mem_cons, text_ok, h1, h2, List.not_mem_nil, false_implies]

/-- **The comments between the functions are harmless.** -/
theorem early_text (B : DirectBlock) : ∀ g ∈ B.section.early, g.1.all (triviaOk true) = true := by
  simp only [DirectBlock.section, List.forall_mem_append, List.forall_mem_cons, List.mem_flatMap,
    List.mem_map, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨⟨by simp only [c', text_ok], ?_⟩, by simp only [text_ok]⟩, ?_⟩
  · rintro g ⟨f, -, hg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp only [text_ok]
  · rintro g ⟨f, -, rfl⟩; simp only [text_ok]

/-! ### The table of the whole contract -/

/-- The table that the quotient's constants make together with the contract's own. -/
theorem constants_consts [NeZero p] (h : Clean D.P) : ConstsOk (constants D) :=
  have ⟨a, b, c, d, e⟩ := constants_ok h
  ⟨a, b, c, d, e⟩

/-- **The contract's table of constants has every name of the direct quotient**, with its value:
    the direct quotient's own are at the end of the list, and `Y_MPTR` and `QUOTIENT_EVAL_MPTR`
    are the contract's. -/
theorem entries_tab [NeZero p] (h : Clean D.P) {m : LayoutPlan} (hy : D.A.y = m.slot .y)
    (hq : D.A.quotEval = m.slot .quotientEval) (code cert : Nat) :
    Entries (tab m code cert (constants_consts h).more) D where
  get l hl a ha := by
    have := fmtOk_more (X := (constants_consts h).more) m code cert a
      (by obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (mem_entries hl ha)
          exact List.mem_map.2 ⟨c, hc, rfl⟩) a.2
    rw [this, beq_self_eq_true]
  var x hx := nameOk_tab hx m code cert
  y := by simp only [hy, text_ok]
  quotEval := by simp only [hq, text_ok]

/-! ### The block -/

/-- **The direct quotient's functions and its section can be printed**, if the three families'
    bodies can. A family's body has to be printable only if there is an identity at all. -/
theorem block_text (hT : Entries T D) (h : Clean D.P) {perm : PermPlan} {ls : List LookupPlan}
    {ts : List QTrash}
    (hp : 0 < D.P.m → okL T true (permBodyPC { D.A.toNativePlan with fold := .weighted D.P.m }
      { perm with first := D.P.gates.length }) = true)
    (hl : 0 < D.P.m → ∀ n, okL T true (lookupBodyPC
      { D.A.toNativePlan with fold := .weighted D.P.m }
      (numberLookups n ls)) = true)
    (ht : 0 < D.P.m → ∀ n, codeOk T true (trashPC D.A.toMainMap (.weighted D.P.m) D.A.tau
      (numberTrash n ts)) = true) :
    (∀ f ∈ (directBlock D perm ls ts).section.fns, fnOk T f = true) ∧
      codeOk T true (directBlock D perm ls ts).section.code = true := by
  have hf : ∀ f ∈ families D perm ls ts, varOk f.name = true ∧ fnOk T f = true := by
    simp only [families, List.forall_mem_append]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> split <;> simp only [List.not_mem_nil, false_implies, implies_true,
      List.forall_mem_singleton] <;> rename_i hn <;> have hm : 0 < D.P.m := by
        simp only [DProgram.m, Counts.total]; omega
    · refine ⟨by simp only [familyPF, text_ok], familyPF_text hT (by simp only [text_ok])
        (familyNote_text _ _ (by simp only [text_ok]) (by simp only [text_ok])) (hp hm)⟩
    · refine ⟨by simp only [familyPF, text_ok], familyPF_text hT (by simp only [text_ok])
        (familyNote_text _ _ (by simp only [text_ok]) (by simp only [text_ok])) (hl hm _)⟩
    · refine ⟨by simp only [familyPF, text_ok], familyPF_text hT (by simp only [text_ok])
        (familyNote_text _ _ (by simp only [text_ok]) (by simp only [text_ok]))
        (by rw [okL_cons, okL_nil, ht hm, Bool.and_self])⟩
  have h5 : fnOk T ((Folding.weighted D.P.m).pow5PF D.A.toMainMap) = true := by
    have h1 : fmtOk T (D.A.numer + 32) (.name "Q_R_MPTR") = true := hT.modulus
    have hv : ∀ x ∈ ["q_pow5", "x", "z", "q_r", "x2"], nameOk T x = true := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact hT.var _ (by simp only [text_ok])
    simp only [Folding.pow5PF, qPow5DirectPF, c', pn, pv, pmulmod, text_ok, h1,
      hv "q_pow5" (by simp), hv "x" (by simp), hv "z" (by simp), hv "q_r" (by simp),
      hv "x2" (by simp)]
  refine ⟨fun f hf' => ?_, sectionPC_text hT h fun f h' => (hf f h').1⟩
  simp only [QuotientSection.fns, DirectBlock.section, directBlock, List.append_nil,
    List.mem_flatMap, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hf'
  obtain ⟨g, hg, hfg⟩ := hf'
  rcases hg with ((rfl | ⟨a, ⟨⟨u, hu⟩, hu', rfl⟩, ha⟩) | rfl) | ⟨a, ha, rfl⟩
  · simp at hfg
  · rcases ha with rfl | rfl
    · rw [List.mem_singleton.1 hfg]; exact identityPF_text hT h hu'
    · simp at hfg
  · rcases List.mem_append.1 hfg with hfg | hfg
    · exact helperPFs_text hT f hfg
    · split at hfg
      · rw [List.mem_singleton.1 hfg]; exact h5
      · simp at hfg
  · rw [List.mem_singleton.1 hfg]; exact (hf a ha).2

end

/-! ### The direct quotient of a plan -/

/-- The words of the lookups do not depend on the numbers of the identities. -/
theorem lookupOk_number {T : Table} : ∀ (n : Nat) {ls : List LookupPlan},
    (∀ l ∈ ls, LookupOk T l) → ∀ l ∈ numberLookups n ls, LookupOk T l
  | _, [], _, _, h => by cases h
  | n, l :: ls, hl, l', h => by
      rw [numberLookups, List.mem_cons] at h
      rcases h with rfl | h
      · have := hl l (by simp)
        exact ⟨this.m, this.hs, this.z, this.zNext, this.chunks, this.table, this.selector⟩
      · exact lookupOk_number _ (fun l h => hl l (List.mem_cons_of_mem _ h)) l' h

/-- The same for the trash arguments. -/
theorem trashOk_number {T : Table} (n : Nat) {ts : List QTrash} (h : ∀ t ∈ ts, TrashOk T t) :
    ∀ t ∈ numberTrash n ts, TrashOk T t := by
  simp only [numberTrash, List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  exact h t.1 (List.fst_mem_of_mem_zipIdx ht)

end Midfall.Proofs.Coverage.Text.Direct

namespace Midfall.Proofs.Coverage.Text
open Midfall.Ir Midfall.Gen Midfall.Gen.Direct Midfall.Halo2 Midfall.Spec Midfall.Assumptions
open Midfall.Spec.Text Midfall.Proofs Midfall.Proofs.Coverage.Text.Direct

/-- **The direct quotient of every plan can be printed and read back.**

    In words: let `d` be what the direct quotient's planner returns for the plan `p`. Then its
    constants can be declared after those of the contract, and with them in the table its functions,
    its block and its comments pass the text test.

    `code` is the hash of the key contract; the hash of the interpreter's certificate is 0, because
    there is no interpreter.

    Strategy: the program is clean, so the names of its constants are different and are in the table
    (`entries_tab`). With the table each line is printable: for the gates by the lemmas on the
    printed trees, for the three families by the lemmas that the interpreter's contract uses.

    Used by `textOk_build`. -/
theorem direct_text {p : Plan} {d : DirectPlan} (hd : DirectOf p d) (code : Nat) :
    SectionText p.layout code 0 (blockOf p d).section := by
  obtain ⟨h1, h2, h3, h4⟩ := directPlan_inv hd.plan
  have h : Clean (p.placed d).P := clean_program h1
  have hT := entries_tab (D := p.placed d) h (m := p.layout) rfl rfl code 0
  have ht := tokenOk (X := (constants_consts h).more) p code 0
  have hA := (quotientAgree p).toNativeAgree
  have hF : 0 < d.program.m → FoldOk (tab p.layout code 0 (constants_consts h).more)
      p.quotientMap.toMainMap (.weighted d.program.m) := fun hm =>
    ⟨hT.main, fun j => hT.power (k := d.program.m - 1 - j) (by
      change _ < d.program.m; omega)⟩
  obtain ⟨hf, hc⟩ := block_text (D := p.placed d) (perm := d.perm) (ls := d.lookups)
    (ts := d.trash) hT h
    (fun hm => okL_perm (P := { p.quotientMap.toNativePlan with fold := .weighted d.program.m })
      ⟨hA.sel, hA.theta, hA.beta, hA.gamma, hA.x, hA.l0, hA.lLast, hA.lBlind⟩ (hF hm)
      (let q := permOk ht h2; ⟨q.vals, q.sigmas, q.zs⟩))
    (fun hm n => okL_lookupBody
      (P := { p.quotientMap.toNativePlan with fold := .weighted d.program.m })
      ⟨hA.sel, hA.theta, hA.beta, hA.gamma, hA.x, hA.l0, hA.lLast, hA.lBlind⟩ (hF hm)
      (lookupOk_number n (lookupsOk ht h3)))
    (fun hm n => codeOk_trash (hF hm) (quotientAgree p).tau (trashOk_number n (trashOk ht h4)))
  exact {
    consts := constants_consts h
    fns := hf
    code := hc
    early := early_text _
    between := by simp only [DirectBlock.section, text_ok]
    glue := fun _ hs => by cases hs }

end Midfall.Proofs.Coverage.Text
