import Midfall.Proofs.Algebra.Stages.Chain
import Midfall.Proofs.Algebra.Stages.Compare
import Midfall.Proofs.Algebra.Stages.Early
import Midfall.Proofs.Algebra.Stages.EarlyCode
import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Algebra.Stages.Linearization
import Midfall.Proofs.Algebra.Stages.Opening
import Midfall.Proofs.Algebra.Stages.Opening.PairBatch
import Midfall.Proofs.Algebra.Stages.Opening.PairVerdict
import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Proofs.Algebra.Stages.Quotient
import Midfall.Proofs.Algebra.Stages.QuotientRel
import Midfall.Proofs.Algebra.Stages.Scope
import Midfall.Proofs.Algebra.Stages.Transcript
import Midfall.Proofs.Algebra.Stages.TranscriptRel

/-!
# Midfall.Proofs.Algebra.Stages.Glue.Chain: the seven sections and the verdict, joined

## Purpose
The statements about the code put together: the eight statements about the sections of the main
block, each as its group states it, composed into one refinement from the entry relation to the
verdict.
Every seam is checked here by Lean: the output relation of the sections before gives the input
relation of the next one, and both name the same typed values. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `stagesOf`: the typed stages of a plan as one `StageFns`.
* `StepThms`: the statements about the sections, one field each.
* `ChainFrames`: what each section does not write of what a later one reads.
* `ChainFacts`: the facts about the plan and the typed stages that the seams use.
* `R1` … `R7`: the relations at the cuts.

## Main statements
* `chain_refines`: the first seven sections refine `(stagesOf …).pre` from `RepEntry` to `R7`.
* `chain_verdict`: the last section is the verdict on `R7`.
* `restC_split`: the meaning of `restC p Q` is the sequence of the two.

## Proof strategy
`Refines.step` (a section seen on the growing typed state) and `Refines.comp`, seven times.

## Assumptions
None: the statements about the sections (`StepThms`), the frames and the facts are hypotheses here.
All are proved for every generated contract: `stepThms_gen`, `chainFacts_gen`
(`Glue/ChainGen.lean`), `chainFrames` (`Glue/ChainFrames.lean`).

## Not covered
The theorems about the sections: the folders that docs/STAGES.md §6 lists.

## References
docs/STAGES.md §2 and §7; `Chain.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars semL look toACodeL dataIx)
open Midfall.Gen (Plan QuotientCode QuotientBlock ThetaSlot VkSlot)

/-! ### Two rules -/

section Rules
variable {α α' β : Type} {W : Slot → Prop} {Sin : α → Store → Prop} {Sout : β → Store → Prop}
  {f : α → Option β} {m : Meaning}

/-- **A section on the growing typed state.** The section reads the part `π a` of the state `a`;
    the relation `R` of the state gives its input; the part `K` of `R` is kept; a fact `F` of the
    typed values that follows from the input is added. -/
theorem Refines.step (h : Refines W Sin Sout f m) (π : α' → α) (R K : α' → Store → Prop)
    (F : α' → β → Prop) (hin : ∀ a σ, R a σ → Sin (π a) σ) (hRK : ∀ a σ, R a σ → K a σ)
    (hK : ∀ a, Stable W (K a)) (hF : ∀ a σ b, R a σ → f (π a) = some b → F a b) :
    Refines W R (fun (b : α' × β) σ => K b.1 σ ∧ Sout b.2 σ ∧ F b.1 b.2)
      (fun a => (f (π a)).map fun b => (a, b)) m := by
  intro a V σ hV ha
  have h' := h (π a) V σ hV (hin a σ ha)
  beta_reduce
  cases hf : f (π a) with
  | none => rw [hf] at h'; exact h'
  | some b =>
      rw [hf] at h'
      obtain ⟨V', σ', hm, hV', hb, hfr⟩ := h'
      exact ⟨V', σ', hm, hV', ⟨hK a σ σ' hfr (hRK a σ ha), hb, hF a σ b ha hf⟩, hfr⟩

/-- A section that hands its input on beside its output: only the output. -/
theorem Refines.snd {S1 : α → Store → Prop}
    (h : Refines W Sin (fun (b : α × β) σ => S1 b.1 σ ∧ Sout b.2 σ)
      (fun a => (f a).map fun b => (a, b)) m) : Refines W Sin Sout f m := by
  intro a V σ hV ha
  have h' := h a V σ hV ha
  beta_reduce at h'
  cases hf : f a with
  | none => rw [hf] at h'; exact h'
  | some b =>
      rw [hf] at h'
      obtain ⟨V', σ', hm, hV', hb, hfr⟩ := h'
      exact ⟨V', σ', hm, hV', hb.2, hfr⟩

end Rules

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The typed stages of a plan**, in the contract's order. -/
def stagesOf (g1 : G1Codec G₁) (gen : G₁) (H : Halo2.Hash) (p : Plan) (vk : VerifyingKey (Fr r)
    G₁) :
    StageFns (Fr r) G₁ where
  acc := accT g1 gen p vk
  transcript := transcriptT g1 H p vk.transcriptRepr
  lagrange := lagrangeT p vk
  quotient := quotientT p vk frDelta
  lin := fun rd => linStage p.lin.k rd.x
  opening := fun rd q lin => openingT p vk gen rd q lin

variable (g1 : G1Codec G₁) (gen : G₁) (c₂ : G2Enc G₂) (params : ParamsVerifierKZG G₁ G₂)
  (H : Halo2.Hash) (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : Plan) (Q : QuotientBlock)
  (vk : VerifyingKey (Fr r) G₁) (c : QuotientCode) (cd : Bytes)

/-- The site of the opening's calls. -/
abbrev openSite : ℕ := lagrangeSite p + 2
/-- The site of the batching's and the pairing's calls. -/
abbrev pairSite : ℕ := lagrangeSite p + 2 + p.fEval.sets.length + 5

/-- **The statements about the sections**, each as its group states it. A field names the theorem
    that proves it. The eighth statement, about the linearization (W5), is `linearization_refines`
    (`Stages/Linearization.lean`); it has no hypothesis, so `chain_refines` uses it directly. -/
structure StepThms : Prop where
  /-- W1: `acc_refines` (`Stages/Accumulator/Refines.lean`). -/
  acc : RefinesIn (accW p) (fun inst _ => InstCd env p inst) (RepAcc g1 p)
    (accT g1 gen p vk) (semL C env ω (accC p))
  /-- W2: `transcript_refines` (`Stages/Transcript/Section.lean`). -/
  transcript : Refines (transcriptW p) (RepIn g1 env p vk.transcriptRepr) (RepReads g1 env p)
    (fun a => transcriptT g1 H p vk.transcriptRepr a.1 a.2)
    (semL C env ω (toACodeL (Midfall.Ir.transcriptPC p.transcript)))
  /-- W3: `lagrange_refines` (`Stages/Lagrange/Refines.lean`). -/
  lagrange : RefinesIn (lagrangeW p) (LagrIn env p vk) (RepLagr p)
    (fun a => lagrangeT p vk a.1 a.2)
    (semL C env ω (toACodeL (Midfall.Ir.lagrangePC p.lagrange (lagrangeSite p))))
  /-- W4: `quotient_refines` (`Stages/Quotient/Block.lean`). -/
  quotient : RefinesIn (quotW p) (QuotIn p) (RepQuot p)
    (fun a => some (quotientT p vk frDelta a.1 a.2))
    (semL C env ω [(Midfall.Ir.Qvm.quotientBlockPC Q.cfg Q.prog Q.parts).toACode])
  /-- W6: `opening_refines` (`Stages/Opening/Section.lean`). -/
  opening : RefinesIn (openingW p) (RepOpenIn g1 env p vk gen)
    (fun (b : OpenArg G₁ × PairIn G₁) σ =>
      RepOpenIn g1 env p vk gen b.1 σ ∧ RepPair g1 p b.2 σ)
    (fun a => (openingT p vk gen a.1 a.2.1 a.2.2).map fun k => (a, k))
    (semL C env ω (openingC p (openSite p)))
  /-- W7: `batch_refines` (`Stages/Opening/PairBatch.lean`). -/
  batch : RefinesIn (batchW p) (RepBatchIn g1 p) (RepPair g1 p)
    (fun a => some (batchT (p := r) H g1 a.1 a.2)) (semL C env ω (batchC p (pairSite p)))
  /-- WV: `verdict_refines` (`Stages/Opening/PairVerdict.lean`). -/
  verdict : RefinesVerdict (fun k σ => RepPair g1 p k σ ∧ RepG2 c₂ params σ) (checkT params)
    (semL C env ω (verdictC p (pairSite p)))

/-! ### The relations at the cuts -/

/-- After the accumulator's check: the entry, its two points, and whether it has any. -/
def R1 (b : St1 (Fr r) G₁) (σ : Store) : Prop :=
  RepEntry g1 c₂ gen params p vk c cd b.1 σ ∧ RepAcc g1 p b.2 σ ∧ b.2.isSome = p.acc.isSome
/-- After the transcript. -/
def R2 (b : St2 (Fr r) G₁) (σ : Store) : Prop :=
  R1 g1 gen c₂ params p vk c cd b.1 σ ∧ RepReads g1 env p b.2 σ ∧
    b.2.qEvals.length = p.sets.length
/-- After the Lagrange block. -/
def R3 (b : St3 (Fr r) G₁) (σ : Store) : Prop :=
  R2 g1 gen c₂ params env p vk c cd b.1 σ ∧ RepLagr p b.2 σ ∧ True
/-- After the quotient block. -/
def R4 (b : St4 (Fr r) G₁) (σ : Store) : Prop :=
  R3 g1 gen c₂ params env p vk c cd b.1 σ ∧ RepQuot p b.2 σ ∧ True
/-- The two words of the linearization. -/
def RepLin (b : Fr r × Fr r) (σ : Store) : Prop :=
  σ (.mem "data" (dataIx p.lin.dataBase p.lin.quotMptr)) = wd b.1 ∧
    σ (.mem "data" (dataIx p.lin.dataBase p.lin.quotMptr + 1)) = wd b.2
/-- After the linearization. -/
def R5 (b : St5 (Fr r) G₁) (σ : Store) : Prop :=
  R4 g1 gen c₂ params env p vk c cd b.1 σ ∧ RepLin p b.2 σ ∧ True
/-- What the last two sections still read of the state before the opening: the key and the
    accumulator's points. -/
def K5 (a : St5 (Fr r) G₁) (σ : Store) : Prop := R1 g1 gen c₂ params p vk c cd a.1.1.1.1 σ
/-- After the opening. -/
def R6 (b : St6 (Fr r) G₁) (σ : Store) : Prop :=
  K5 g1 gen c₂ params p vk c cd b.1 σ ∧ RepPair g1 p b.2 σ ∧ True
/-- After the batching: the key and the two points. -/
def R7 (b : St7 (Fr r) G₁) (σ : Store) : Prop :=
  RepEntry g1 c₂ gen params p vk c cd b.1.1.1.1.1.1.1 σ ∧ RepPair g1 p b.2 σ

/-- **What each section does not write of what a later one reads.** -/
structure ChainFrames : Prop where
  /-- The accumulator's check keeps the key. -/
  acc : ∀ a, Stable (accW p) (RepEntry g1 c₂ gen params p vk c cd a)
  /-- The transcript keeps the key and the accumulator's points. -/
  transcript : ∀ a, Stable (transcriptW p) (R1 g1 gen c₂ params p vk c cd a)
  /-- The Lagrange block keeps them and the reads. -/
  lagrange : ∀ a, Stable (lagrangeW p) (R2 g1 gen c₂ params env p vk c cd a)
  /-- The quotient block keeps them and the Lagrange values. -/
  quotient : ∀ a, Stable (quotW p) (R3 g1 gen c₂ params env p vk c cd a)
  /-- The linearization keeps all of it. -/
  lin : ∀ a, Stable (linW p.lin) (R4 g1 gen c₂ params env p vk c cd a)
  /-- The opening keeps the key and the accumulator's points. -/
  opening : ∀ a, Stable (openingW p) (K5 g1 gen c₂ params p vk c cd a)
  /-- The batching keeps the key. -/
  batch : ∀ a, Stable (batchW p) (RepEntry g1 c₂ gen params p vk c cd a)

/-- **The facts about the plan and the typed stages that the seams use.** -/
structure ChainFacts : Prop where
  /-- The environment's calldata is `cd`. -/
  calldata : env.calldata = cd.data.toList
  /-- The public inputs of an encoding are in the calldata (`instCd_of_calldataOf`,
      `Stages/Entry/Calldata.lean`). -/
  instCd : ∀ (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)), inst.size = p.ni →
    ms.map Msg.slot = planKinds p →
    env.calldata = (calldataOf g1 ms (inst.toList.map frWord)).data.toList → InstCd env p inst
  /-- The accumulator's check gives points exactly when the plan has an accumulator. -/
  accSome : ∀ inst o, accT g1 gen p vk inst = some o → o.isSome = p.acc.isSome
  /-- The typed transcript reads one evaluation at `x3` for each point set. -/
  qEvals : ∀ inst ms rd, transcriptT g1 H p vk.transcriptRepr inst ms = some rd →
    rd.qEvals.length = p.sets.length
  /-- The key has the plan's number of fixed commitments (`PlanError.keyShape`). -/
  fixed : vk.fixedCommitments.size = p.protocol.fixedColumns
  /-- And of permutation commitments (`PlanError.countsAgree`). -/
  perm : vk.permutation.commitments.size = p.protocol.permColumns

variable {g1 gen c₂ params H C env ω p Q vk c cd}

omit [Module (ZMod r) (Additive G₂)] in
/-- The entry gives the public inputs in the calldata. -/
theorem ChainFacts.inst (hf : ChainFacts g1 gen H env p vk cd) {a : St0 (Fr r) G₁} {σ : Store}
    (h : RepEntry g1 c₂ gen params p vk c cd a σ) : InstCd env p a.1 :=
  hf.instCd a.1 a.2 h.ni h.kinds (by rw [hf.calldata, h.cd])

/-- **The first seven sections refine the seven typed stages**, from the entry relation to the
    relation before the pairing.

    In words: from a store that holds the key, on the calldata of an encoding, the code of the
    accumulator's check, the transcript, the Lagrange block, the quotient block, the
    linearization, the opening and the batching ends normally with the two points of the pairing
    where `(stagesOf …).pre` has a value, and rejects where it has none. -/
theorem chain_refines (hs : StepThms g1 gen c₂ params H C env ω p Q vk)
    (hfr : ChainFrames g1 gen c₂ params env p vk c cd) (hf : ChainFacts g1 gen H env p vk cd) :
    ∃ W, Refines W (RepEntry g1 c₂ gen params p vk c cd) (R7 g1 gen c₂ params p vk c cd)
      ((stagesOf g1 gen H p vk).pre H g1)
      (seqM (seqM (seqM (seqM (seqM (seqM (semL C env ω (accC p))
        (semL C env ω (toACodeL (Midfall.Ir.transcriptPC p.transcript))))
        (semL C env ω (toACodeL (Midfall.Ir.lagrangePC p.lagrange (lagrangeSite p)))))
        (semL C env ω [(Midfall.Ir.Qvm.quotientBlockPC Q.cfg Q.prog Q.parts).toACode]))
        (semL C env ω [(Midfall.Ir.linearizationPC p.lin).toACode]))
        (semL C env ω (openingC p (openSite p))))
        (semL C env ω (batchC p (pairSite p)))) := by
  have s1 := hs.acc.refines.step (fun a : St0 (Fr r) G₁ => a.1)
    (RepEntry g1 c₂ gen params p vk c cd) (RepEntry g1 c₂ gen params p vk c cd)
    (fun _ (o : Option (G₁ × G₁)) => o.isSome = p.acc.isSome) (fun a σ h => hf.inst h)
    (fun _ _ h => h) hfr.acc (fun a σ b _ h => hf.accSome _ _ h)
  have s2 := hs.transcript.step (fun a : St1 (Fr r) G₁ => a.1)
    (R1 g1 gen c₂ params p vk c cd) (R1 g1 gen c₂ params p vk c cd)
    (fun _ (rd : Reads (Fr r) G₁) => rd.qEvals.length = p.sets.length)
    (fun a σ h => ⟨by rw [hf.calldata, h.1.cd], h.1.ni, h.1.kinds, h.1.key.digest⟩)
    (fun _ _ h => h) hfr.transcript (fun a σ b _ h => hf.qEvals _ _ _ h)
  have s3 := hs.lagrange.refines.step (fun a : St2 (Fr r) G₁ => (a.1.1.1, a.2))
    (R2 g1 gen c₂ params env p vk c cd) (R2 g1 gen c₂ params env p vk c cd) (fun _ _ => True)
    (fun a σ h => ⟨hf.inst h.1.1, h.1.1.key.toRepRoots, h.2.1.x⟩) (fun _ _ h => h) hfr.lagrange
    (fun _ _ _ _ _ => trivial)
  have s4 := hs.quotient.refines.step (fun a : St3 (Fr r) G₁ => (a.1.2, a.2))
    (R3 g1 gen c₂ params env p vk c cd) (R3 g1 gen c₂ params env p vk c cd) (fun _ _ => True)
    (fun a σ h => QuotIn.of h.1.2.1 h.2.1) (fun _ _ h => h) hfr.quotient
    (fun _ _ _ _ _ => trivial)
  have s5 := (linearization_refines C env ω p.lin).step (fun a : St4 (Fr r) G₁ => a.1.1.2.x)
    (R4 g1 gen c₂ params env p vk c cd) (R4 g1 gen c₂ params env p vk c cd) (fun _ _ => True)
    (fun a σ h => h.1.1.2.1.x) (fun _ _ h => h) hfr.lin (fun _ _ _ _ _ => trivial)
  have s6 := (Refines.snd hs.opening.refines).step
    (fun a : St5 (Fr r) G₁ => ((a.1.1.1.2, a.1.2, a.2) : OpenArg G₁))
    (R5 g1 gen c₂ params env p vk c cd) (K5 g1 gen c₂ params p vk c cd) (fun _ _ => True)
    (fun a σ h =>
      { reads := h.1.1.1.2.1
        key := h.1.1.1.1.1.key.forOpening hf.fixed hf.perm
        quotEval := h.1.2.1.eval
        buckets := h.1.2.1.buckets
        split := h.2.1.1
        oneMinus := h.2.1.2
        qEvalsLength := h.1.1.1.2.2 })
    (fun a σ h => h.1.1.1.1) hfr.opening (fun _ _ _ _ _ => trivial)
  have s7 := hs.batch.refines.step (fun a : St6 (Fr r) G₁ => (a.1.1.1.1.1.2, a.2))
    (R6 g1 gen c₂ params p vk c cd)
    (fun a σ => RepEntry g1 c₂ gen params p vk c cd a.1.1.1.1.1.1 σ) (fun _ _ => True)
    (fun a σ h => ⟨h.1.2.2, h.1.2.1, h.2.1⟩) (fun a σ h => h.1.1) (fun a => hfr.batch _)
    (fun _ _ _ _ _ => trivial)
  exact ⟨_, ((((((s1.comp s2).comp s3).comp s4).comp s5).comp s6).comp s7).mono (fun _ h => h)
    (fun b σ h => ⟨h.1, h.2.1⟩)⟩

/-- **The last section is the verdict** on the relation before the pairing: it returns `true`
    when the check of the two points holds, and rejects otherwise. -/
theorem chain_verdict (hs : StepThms g1 gen c₂ params H C env ω p Q vk) :
    RefinesVerdict (R7 g1 gen c₂ params p vk c cd) (fun b => checkT params b.2)
      (semL C env ω (verdictC p (pairSite p))) := fun b V σ hV h =>
  hs.verdict b.2 V σ hV ⟨h.2, ⟨h.1.key.g2, h.1.key.negSG2⟩⟩

/-- **The code after the key load is the seven sections and then the verdict.** -/
theorem restC_split :
    semL C env ω (restC p Q) =
      seqM (seqM (seqM (seqM (seqM (seqM (seqM (semL C env ω (accC p))
        (semL C env ω (toACodeL (Midfall.Ir.transcriptPC p.transcript))))
        (semL C env ω (toACodeL (Midfall.Ir.lagrangePC p.lagrange (lagrangeSite p)))))
        (semL C env ω [(Midfall.Ir.Qvm.quotientBlockPC Q.cfg Q.prog Q.parts).toACode]))
        (semL C env ω [(Midfall.Ir.linearizationPC p.lin).toACode]))
        (semL C env ω (openingC p (openSite p))))
        (semL C env ω (batchC p (pairSite p))))
        (semL C env ω (verdictC p (pairSite p))) := by
  unfold restC
  simp only [semL_seqM, seqM_assoc]
  rfl

end

end Midfall.Proofs.Algebra.Stages
