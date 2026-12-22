import Midfall.Proofs.Coverage.Sections.OfBuild
import Midfall.Proofs.Coverage.Text.Direct.Main
import Midfall.Proofs.Coverage.Text.KeyNotes
import Midfall.Proofs.Coverage.Text.Values

/-!
# Midfall.Proofs.Coverage.Text.Main: the generator's text test never fails

## Purpose
`assemble` refuses its records if their text would not read back as the code (`textOk`). This file
shows that it never does so for the records of the planner. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `cstsOk_main`: the main block can be read back, whatever the quotient's part, if that can be
  printed (`SectionText`).
* `textOk_contracts`: so can the two contracts of a plan.
* `vm_text`, `QuotientOf.text`, `QuotientOf.notes`: the parts that the two planners make for the
  quotient can be printed.
* `textOk_build`: **if the planner succeeds, its records pass the text test**, with either option
  for the quotient.

## Proof strategy
The main block is a list of parts, and there is a lemma for each part. The records of `Plan.build`
are those of `BuildOf`; the rest are the equations of `Midfall.Proofs.Coverage.Text.Values`.

## Assumptions
None: the only hypothesis is that `Plan.build` succeeds.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`; `recordsAgree` in
`Midfall/Gen/Assemble.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Spec Midfall.Assumptions
variable {p : Plan} {code cert : Nat}

/-- **The main block can be printed and read back**, whatever the quotient's part, if that can. -/
theorem cstsOk_main (hp : p.protocol.advicePhases.length = p.protocol.challengePhases.length)
    {Q : QuotientSection} (hQ : SectionText p.layout code cert Q) :
    cstsOk (tab p.layout code cert hQ.consts.more) true (partsCst (p.main code cert Q).parts) =
      true := by
  -- Strategy: a name for the table, then one fact for each part of the block; `simp` puts them
  -- together along the list of parts.
  have q1 : Q.fns.all (fnOk (tab p.layout code cert hQ.consts.more)) = true :=
    List.all_eq_true.2 hQ.fns
  have q2 : codeOk (tab p.layout code cert hQ.consts.more) true Q.code = true := hQ.code
  have q3 := hQ.early
  have q4 := hQ.between
  have q5 := hQ.glue
  generalize hQ.consts.more = X at q1 q2 ⊢
  have hc : ∀ l, cstsOk (tab p.layout code cert X) true (toCstL l) =
      okL (tab p.layout code cert X) true l := fun _ => rfl
  have hf : ∀ f : PFn, cstsOk (tab p.layout code cert X) true f.toCst =
      fnOk (tab p.layout code cert X) f := fun _ => rfl
  have h1 : okL (tab p.layout code cert X) true (guardPC p.input.render.layout) = true :=
    okL_guard rfl
  have hacc : ∀ P, p.acc = some P → p.layout.thetaMptr = P.thetaMptr ∧
      p.layout.instanceCptr = P.instanceCptr := by
    intro P h
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, rfl⟩
  have h2 : (accHelpersPF p.acc).all (fnOk (tab p.layout code cert X)) = true :=
    List.all_eq_true.2 (fnOk_accHelpers (fun P h => (hacc P h).1) fun P h => (hacc P h).2)
  have h3 : okL (tab p.layout code cert X) true (p.main code cert Q).accPart = true := by
    unfold MainPlan.accPart
    split
    · exact okL_accPrecheck _
    · rfl
  have h4 : codeOk (tab p.layout code cert X) true (vkLoadPC (p.keyLoad code cert)) = true :=
    codeOk_vkLoad rfl rfl rfl rfl rfl rfl rfl
  have h5 : okL (tab p.layout code cert X) true (transcriptPC p.transcript) = true :=
    okL_transcript (transcriptAgree hp)
  have h6 : ∀ s, okL (tab p.layout code cert X) true (lagrangePC p.lagrange s) = true :=
    okL_lagrange rfl rfl rfl rfl
  have h7 : codeOk (tab p.layout code cert X) true (linearizationPC p.lin) = true :=
    codeOk_lin rfl rfl
  have h8 : ∀ s n, codeOk (tab p.layout code cert X) true
      (p.opening.openingPC s n (fEvalBodyPC p.fEval s)) = true := fun s n =>
    (openingAgree p).opening s n (okL_fEval (fEvalAgree p) s)
  have h9 : ∀ b s, okL (tab p.layout code cert X) true (finalPairingPC p.pairing b s) = true :=
    okL_finalPairing rfl
  have h10 : okL (tab p.layout code cert X) true (finalPC p.pairing.lowMptr) = true :=
    okL_final rfl
  have h11 : ∀ i j k, fnOk (tab p.layout code cert X) (ecPairingPF p.pairing i j k) = true :=
    fnOk_ecPairing rfl
  have h12 : fnOk (tab p.layout code cert X)
      (transcriptInitPF p.transcript.transcriptMptr) = true :=
    fnOk_transcriptInit rfl
  have h13 : ∀ w rc ic, fnOk (tab p.layout code cert X)
      (squeezePF p.transcript.transcriptMptr w rc ic) = true := fnOk_squeeze rfl
  rw [QuotientSection.fns, List.all_append, Bool.and_eq_true] at q1
  rw [List.all_append, Bool.and_eq_true] at q4
  have h14 : cstsOk (tab p.layout code cert X) true
      ((Q.early.map fun g => MainPart.fns g.1 g.2 none).flatMap MainPart.cst) = true := by
    have he := List.all_eq_true.1 q1.1
    generalize Q.early = gs at q3 he
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        have h1 := cstsOk_trivia (T := tab p.layout code cert X) (cm := true) g.1
        have h2 := ih (fun g' h => q3 g' (List.mem_cons_of_mem _ h)) fun f h =>
          he f (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)
        have h3 : g.2.all (fnOk (tab p.layout code cert X)) = true := List.all_eq_true.2
          fun f h => he f (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)
        simp only [List.map_cons, List.flatMap_cons, MainPart.cst, cstsOk_append, h1, h2,
          cstsOk_fns, h3, q3 g (List.mem_cons_self ..), Bool.and_self]
  have h15 : cstsOk (tab p.layout code cert X) true (MainPart.fns Q.intro Q.helpers Q.glue).cst =
      true := by
    have h1 : cstsOk (tab p.layout code cert X) true
        (Q.intro.map .trivia ++ Q.helpers.flatMap PFn.toCst) = true := by
      rw [cstsOk_append, cstsOk_trivia, cstsOk_fns, q4.2, q1.2]; rfl
    cases hg : Q.glue with
    | none => exact h1
    | some s =>
        exact (cstsOk_postLast (q5 s (by rw [hg]; rfl)) _ _).trans h1
  have h16 : okL (tab p.layout code cert X) true (rAndSuccessPC Q.afterEarly) = true :=
    okL_rAndSuccess q4.1
  simp only [Plan.main] at h3 ⊢
  simp only [partsCst, MainPlan.parts, MainPlan.helperParts, List.cons_append, List.nil_append,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, h14,
    MainPart.cst, List.map_nil, cstsOk_append, cstsOk_trivia, cstsOk_fns, hc, hf, okL_cons,
    okL_nil, List.all_cons, List.all_nil, fnOk_scalarInv, fnOk_commonWord, fnOk_g1,
    fnOk_batchInvert, keyGap, returnGap, triviaOk, Bool.and_self, Bool.true_and,
    Bool.and_true, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h16, q2]
  exact h15

/-- **The records of the two contracts of a plan can be printed and read back**, whatever the
    quotient, if its part of the verifier (`hQ`) and the comments in its part of the key contract
    (`hn`) can. -/
theorem textOk_contracts {c : QuotientCode} {Q : QuotientSection} {K : KeyPlan}
    (hp : p.protocol.advicePhases.length = p.protocol.challengePhases.length)
    (hQ : SectionText p.layout code c.certHash Q) (hn : NotesOk c.notes)
    (hK : p.keyPlan c = .ok K) : textOk (p.shell code c.certHash Q.consts)
      (partsCst (p.main code c.certHash Q).parts) K = true := by
  -- the key contract
  unfold Plan.keyPlan at hK
  dsimp only at hK
  split at hK
  · cases hK
  obtain ⟨hname, hi, hs, hw, hnotes⟩ := keyPlan_of hK
  -- the main block, then the lines around it, then the names
  have hm := cstsOk_main hp hQ
  have hl := all_shellLines (P := p.shell code c.certHash Q.consts) rfl rfl rfl rfl rfl
    hQ.consts.line hm
  have ht := (Proofs.Text.constTable_shellLines (p.shell code c.certHash Q.consts)
    (partsCst (p.main code c.certHash Q).parts)).trans
      (congrArg (· ++ _) (constTable_constLines p.layout code c.certHash))
  have hv : printable (shellLines (p.shell code c.certHash Q.consts)
      (partsCst (p.main code c.certHash Q).parts)) = true := by
    rw [printable_eq, readTable, ht, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨nodup_scope_more p.layout code c.certHash hQ.consts.more, hl⟩
  have hk : printable (keyLines K) = true := printable_key (hname ▸ hi) (hnotes ▸ hn)
  have hs : (K.size == K.words.size) = true := beq_iff_eq.2 hs
  rw [textOk, hv, hk, hs, hw]
  rfl

/-- **The interpreter's part of the verifier can be printed.** It has no constants of its own. -/
theorem vm_text {H : Hash} {q : CompiledQuotient} (hq : p.compile H = .ok q) {b : QuotientBlock}
    (hb : q.block = .ok b) (code cert : Nat) : SectionText p.layout code cert b.section := by
  obtain ⟨c, h1, hq⟩ := bind_ok hq
  obtain ⟨_, -, hq⟩ := bind_ok hq
  obtain ⟨q', h2, hq⟩ := bind_ok hq
  cases hq
  obtain ⟨hB, hf⟩ := codeOk_compiled (tokenOk (X := .none) p code cert) (quotientAgree p) h1 h2 hb
  exact
    { consts := .nil
      fns := fun f h => fnOk_qHelper (hf f h)
      code := hB
      early := fun _ h => absurd h List.not_mem_nil
      between := by simp only [QuotientBlock.section, emptyInclude, qHelpersTrivia, text_ok]
      glue := fun s h => by
        obtain rfl : bar = s := Option.some.inj h
        simp only [bar, noteLit] }

/-- **The quotient's part of the verifier can be printed**, for either option. -/
theorem _root_.Midfall.Proofs.QuotientOf.text {H : Hash} {c : QuotientCode} {Q : QuotientSection}
    (h : QuotientOf H p c Q) (code : Nat) : SectionText p.layout code c.certHash Q := by
  cases h with
  | vm _ hq hb => exact vm_text hq hb code _
  | direct hd => exact direct_text hd code

/-- **The comments in its part of the key contract can be printed**: the interpreter has none. -/
theorem _root_.Midfall.Proofs.QuotientOf.notes {H : Hash} {c : QuotientCode} {Q : QuotientSection}
    (h : QuotientOf H p c Q) : NotesOk c.notes := by
  cases h with
  | vm _ _ _ => exact .nil
  | direct _ => exact direct_notes p _

/-- **The records of the planner can be printed and read back.** -/
theorem textOk_build {H : Hash} {I : GenInput} {A : Contracts} (h : Plan.build H I = .ok A) :
    textOk A.shell (partsCst A.main.parts) A.key = true := by
  obtain ⟨p₀, c, Q, hB⟩ := build_inv h
  rw [hB.shell, hB.main]
  exact textOk_contracts (phases_of_plan hB.plan_of) (hB.quot.text _) hB.quot.notes
    hB.key
end Midfall.Proofs.Coverage.Text
