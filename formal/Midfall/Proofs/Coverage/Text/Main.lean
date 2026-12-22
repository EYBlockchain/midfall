import Midfall.Proofs.Coverage.Text.Key
import Midfall.Proofs.Coverage.Text.Values

/-!
# Midfall.Proofs.Coverage.Text.Main: the generator's text test never fails

## Purpose
`assemble` refuses its records if their text would not read back as the code (`textOk`). This file
shows that it never does so for the records of the planner. Layer: coverage (SPEC §3).

## Main definitions
* `BlockOk`: the test of the quotient's block and helper functions.

## Main statements
* `cstsOk_main`: the main block can be read back.
* `textOk_build`: **if the planner succeeds, its records pass the text test**.

## Proof strategy
The main block is a list of parts, and there is a lemma for each part. `Plan.build` is taken apart
to get the compiled quotient and the key; the rest are the equations of
`Midfall.Proofs.Coverage.Text.Values`.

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

/-- What the quotient's block has to satisfy. -/
structure BlockOk (T : Table) (b : QuotientBlock) : Prop where
  block : codeOk T true (quotientBlockPC b.cfg b.prog b.parts) = true
  helpers : ∀ f ∈ b.helpers, f ∈ [qPow5PF, qLimb7PF false, qLimb7PF true]

/-- **The main block**, whatever the quotient's block, if that is good. -/
theorem cstsOk_main (hp : p.protocol.advicePhases.length = p.protocol.challengePhases.length)
    {b : QuotientBlock} (hb : BlockOk (tab p.layout code cert) b) :
    cstsOk (tab p.layout code cert) true (partsCst (p.main code cert b).parts) = true := by
  have hc : ∀ l, cstsOk (tab p.layout code cert) true (toCstL l) =
      okL (tab p.layout code cert) true l := fun _ => rfl
  have hf : ∀ f : PFn, cstsOk (tab p.layout code cert) true f.toCst =
      fnOk (tab p.layout code cert) f := fun _ => rfl
  have h1 : okL (tab p.layout code cert) true (guardPC p.input.render.layout) = true :=
    okL_guard rfl
  have hacc : ∀ P, p.acc = some P → p.layout.thetaMptr = P.thetaMptr ∧
      p.layout.instanceCptr = P.instanceCptr := by
    intro P h
    obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, rfl⟩
  have h2 : (accHelpersPF p.acc).all (fnOk (tab p.layout code cert)) = true :=
    List.all_eq_true.2 (fnOk_accHelpers (fun P h => (hacc P h).1) fun P h => (hacc P h).2)
  have h3 : okL (tab p.layout code cert) true (p.main code cert b).accPart = true := by
    unfold MainPlan.accPart
    split
    · exact okL_accPrecheck _
    · rfl
  have h4 : codeOk (tab p.layout code cert) true (vkLoadPC (p.keyLoad code cert)) = true :=
    codeOk_vkLoad rfl rfl rfl rfl rfl rfl rfl
  have h5 := okL_transcript (code := code) (cert := cert) (transcriptAgree hp)
  have h6 : ∀ s, okL (tab p.layout code cert) true (lagrangePC p.lagrange s) = true :=
    okL_lagrange rfl rfl rfl rfl
  have h7 : codeOk (tab p.layout code cert) true (linearizationPC p.lin) = true :=
    codeOk_lin rfl rfl
  have h8 : ∀ s n, codeOk (tab p.layout code cert) true
      (p.opening.openingPC s n (fEvalBodyPC p.fEval s)) = true := fun s n =>
    (openingAgree p).opening s n (okL_fEval (fEvalAgree p) s)
  have h9 : ∀ b s, okL (tab p.layout code cert) true (finalPairingPC p.pairing b s) = true :=
    okL_finalPairing rfl
  have h10 : okL (tab p.layout code cert) true (finalPC p.pairing.lowMptr) = true :=
    okL_final rfl
  have h11 : ∀ i j k, fnOk (tab p.layout code cert) (ecPairingPF p.pairing i j k) = true :=
    fnOk_ecPairing rfl
  have h12 : fnOk (tab p.layout code cert) (transcriptInitPF p.transcript.transcriptMptr) = true :=
    fnOk_transcriptInit rfl
  have h13 : ∀ w rc ic, fnOk (tab p.layout code cert)
      (squeezePF p.transcript.transcriptMptr w rc ic) = true := fnOk_squeeze rfl
  have h14 : b.helpers.all (fnOk (tab p.layout code cert)) = true :=
    List.all_eq_true.2 fun f hf => fnOk_qHelper (hb.helpers f hf)
  have h15 : noteOk bar = true := by simp only [bar, noteLit]
  have h16 : qHelpersTrivia.all (triviaOk true) = true := by
    simp only [qHelpersTrivia, text_ok]
  have h17 := hb.block
  simp only [Plan.main] at h3 ⊢
  simp only [partsCst, MainPlan.parts, MainPlan.helperParts, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, MainPart.cst, List.map_nil,
    cstsOk_append, cstsOk_trivia, cstsOk_fns, cstsOk_postLast h15, hc, hf, okL_cons, okL_nil,
    List.all_cons, List.all_nil, fnOk_scalarInv, fnOk_commonWord, fnOk_g1, fnOk_batchInvert,
    okL_rAndSuccess, keyGap, returnGap, triviaOk, Bool.and_self, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14, h16, h17]

/-- A step that succeeds, whatever its errors are renamed to. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

/-- The records made from a compiled quotient can be printed and read back. -/
theorem textOk_contracts {H : Hash} {q : CompiledQuotient} {b : QuotientBlock} {A : Contracts}
    (hp : p.protocol.advicePhases.length = p.protocol.challengePhases.length)
    (hq : p.compile H = .ok q) (hb : q.block = .ok b) (h : p.contracts H q b = .ok A) :
    textOk A.shell (partsCst A.main.parts) A.key = true := by
  -- the compiler's result
  unfold Plan.compile at hq
  obtain ⟨c, h1, hq⟩ := bind_ok hq
  obtain ⟨cert, -, hq⟩ := bind_ok hq
  obtain ⟨q', h2, hq⟩ := bind_ok hq
  cases hq
  -- the contracts
  unfold Plan.contracts at h
  obtain ⟨K, hK, h⟩ := bind_ok h
  cases h
  unfold Plan.keyPlan at hK
  dsimp only at hK
  split at hK
  · cases hK
  obtain ⟨hn, hi, hs, hw⟩ := keyPlan_of hK
  -- the main block, then the lines around it, then the names
  generalize hc : codehashOf H K = code
  have hB := codeOk_compiled (tokenOk p code cert) (quotientAgree p) h1 h2 hb
  have hm := cstsOk_main hp ⟨hB.1, hB.2⟩
  have hl := all_shellLines (P := p.shell code cert) rfl rfl rfl rfl rfl hm
  have ht := (Proofs.Text.constTable_shellLines (p.shell code cert)
    (partsCst (p.main code cert b).parts)).trans (constTable_constLines _ _ _)
  have hv : printable (shellLines (p.shell code cert) (partsCst (p.main code cert b).parts)) =
      true := by
    rw [printable_eq, readTable, ht, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨nodup_scope _ _ _, hl⟩
  have hk : printable (keyLines K) = true := printable_key (hn ▸ hi)
  have hs : (K.size == K.words.size) = true := beq_iff_eq.2 hs
  change textOk (p.shell code cert) (partsCst (p.main code cert b).parts) K = true
  rw [textOk, hv, hk, hs, hw]
  rfl

/-- The records that `Plan.complete` returns can be printed and read back. -/
theorem textOk_complete {H : Hash} {A : Contracts}
    (hp : p.protocol.advicePhases.length = p.protocol.challengePhases.length)
    (h : p.complete H = .ok A) : textOk A.shell (partsCst A.main.parts) A.key = true := by
  unfold Plan.complete at h
  obtain ⟨⟨p', q⟩, h1, h⟩ := bind_ok h
  obtain ⟨b, h2, h⟩ := bind_ok h
  have h1 := mapError_ok h1
  unfold Plan.compiled at h1
  obtain ⟨p'', h3, h1⟩ := bind_ok h1
  obtain ⟨q', h4, h1⟩ := bind_ok h1
  cases h1
  -- the plan with its sizes has the same phases
  have hp' : p'.protocol = p.protocol := by
    unfold Plan.withSizes at h3
    obtain ⟨s, -, h3⟩ := bind_ok h3
    cases h3
    rfl
  exact textOk_contracts (hp' ▸ hp) h4 (mapError_ok h2) (mapError_ok h)

/-- **The records of the planner can be printed and read back.** -/
theorem textOk_build {H : Hash} {I : GenInput} {A : Contracts} (h : Plan.build H I = .ok A) :
    textOk A.shell (partsCst A.main.parts) A.key = true := by
  unfold Plan.build at h
  obtain ⟨p₀, h0, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  exact textOk_complete (phases_of_plan (mapError_ok h0)) h
end Midfall.Proofs.Coverage.Text

