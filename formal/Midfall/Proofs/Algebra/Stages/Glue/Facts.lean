import Midfall.Proofs.Algebra.Stages.Glue.OfGen
import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Entry.Kinds
import Midfall.Proofs.Algebra.Stages.TranscriptVKey
import Midfall.Proofs.Coverage.Sections.HelperTable

/-!
# Midfall.Proofs.Algebra.Stages.Glue.Facts: what a successful run of the generator guarantees

## Purpose
The theorems about the sections of the contract have hypotheses that are true of every generated
contract: the memory is small, a helper is in the table of functions, the interpreter's program is
well-formed. This file collects them, one field each, and proves them from the generator's success.
The joining of the sections (`goodPath_gen`), the statement on garbage (`garbage_gen`) and the
comparison with the Reference (`agrees_gen`) take them from here; the last two are in
`Midfall/Proofs/Algebra/Main.lean`. Layer: algebra (SPEC §10); docs/STAGES.md §5.

## Main definitions
* `RunFacts`: **the facts about the plan, the memory, the interpreter's program and the helpers.**
  They do not speak of the typed key.
* `TypedFacts`: **the facts about the typed key**, whose encoding the generator read.

## Main statements
* `runFacts`: `RunFacts`, for an assembled contract and the steps of its quotient's planner.
* `Generated.facts`: `RunFacts` from `Generated`; this is what a proof with the hypothesis
  `Generated` uses.
* `typedFacts`: `TypedFacts` from `RunFacts` and `Decodes`.
* `keccakIs_callEnv`: in the environment of a call `keccak256` is the hash function `H`.

## Proof strategy
* Memory. The last stage makes a layout, and every region of a layout ends below `2^32`
  (`Layout.bounded`). The region `inv` ends where the memory of the contract ends. The bounds on the
  calldata and on the Lagrange table are `calldata_bound` and `lagrange_bound`.
* The planner's checks, one by one: `checked_of_plan`.
* Program: `wf_of_plan`, with the bound on the memory and the planner's check that the key has a
  commitment.
* Helpers. The table of the main block is a list: seven helpers, the accumulator's, the quotient's.
  A name is looked up in it by computation, in each of the few cases: which kind of accumulator,
  which of the quotient's three helpers (`accHelpers_table`, `Coverage.quot_lookup`).
* Typed key. `VerifyingKey.mapG` changes the commitments and nothing else.

## Assumptions
None.

## Not covered
* That there are at most eight point sets: no statement of the algebra needs it, and it is not true
  of every generated contract (the check of the main block refuses a ninth set only when its loop is
  rolled).
* `OpenShape` (`OpeningRel.lean`), the shape of the opening: `openShape_of_plan`
  (`Stages/OpeningRef/Shape.lean`).
* What the typed stages return (`accSome`, `qEvals` of the chain's facts): these are not about the
  generator.

## References
docs/STAGES.md §5 and §7; `Midfall/Gen/Plan/Protocol.lean` (`checkInput`, `keyChecks`);
`Midfall/Gen/MemoryMap.lean` (`LayoutPlan`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (PFn siSig)
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientBlock)

/-! ### The facts -/

/-- **What a successful run of the generator guarantees**, one fact for each field: `A` are the
    artifacts for the input `I`, `p` is their plan, `Q` the quotient's part of the main block and
    `D` the steps of the quotient's planner to it.

    A field names the theorem that has it as a hypothesis, and its file under
    `Midfall/Proofs/Algebra/Stages/`. -/
structure RunFacts (I : GenInput) (A : Artifacts) (p : Plan) (Q : QuotientBlock) (D : QSteps) :
    Prop where
  /-- **The quotient's part is the planner's**, and `D` are the steps to it. For `QPlanned.parts`:
      every statement about the quotient block (`Quotient/`). -/
  quot : QuotOf p Q D
  /-- The plan is about the input that was given to the generator. For the entry (`entry`,
      `Entry/Main.lean`) and wherever the key of the plan is compared with the typed key. -/
  input : p.input = I
  /-- The plan has as many public inputs as the input says. The chain counts with the plan, the
      final theorem with the input. -/
  numInstances : p.ni = I.ni
  /-- **Fewer than `2^31` public inputs**, which the Rust verifier counts with a 32-bit number. For
      `run_ok`, `mirror` (`TranscriptV.lean`). In fact the public inputs and the blinding factors
      are at most 173 together: the table of the Lagrange block has a word for each of them and two
      more, and must fit in its room of 175 words (`PlanError.lagrangeTable`). -/
  ni : p.ni < 2 ^ 31
  /-- **The plan and the Reference cut challenges alike**: both take the option from the generator's
      input. For `mirror` (`TranscriptV.lean`). -/
  cut : (Features.of I.render).truncatedChallenges = p.input.render.truncatedChallenges
  /-- **Each phase of the proof has its list of challenges.** For `transcript_refines`
      (`Transcript/Section.lean`) and `transcript_total` (`TranscriptV.lean`). -/
  phases : PhasesFit p
  /-- **The key has a commitment** (`PlanError.keyShape`, "no commitment"). For `wf_of_plan`: the
      interpreter reads whole words of its program, so a word must follow the program. -/
  commitment : 0 < (p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).size
  /-- **The contract's memory ends below `2^32`**, so the address of a word in it is far from
      overflowing a machine word. For `wf_of_plan`. -/
  memory : p.layout.traceMptr < 2 ^ 32
  /-- **The table of the Lagrange block fits in its room**: it ends below the word
      `Q_EVAL_CPTR_MPTR`, so it lies over no value that a later section reads. For `garbage`
      (`Garbage/Accepted.lean`). -/
  lagr : LagrFits p
  /-- **No address of that table overflows.** For `lagrange_refines` (`Lagrange/Refines.lean`). -/
  tableEnd : p.lagrange.xN + 32 * (p.lagrange.den + 1) < 2 ^ 256
  /-- **No position in the calldata overflows**: the last public input ends below `2^256`. For
      `transcript_refines` (`TrCtx.fits`), `acc_refines` (`Accumulator/Refines.lean`),
      `lagrange_refines` and `garbage`. -/
  calldataEnd : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256
  /-- The position of the number of public inputs, right after the proof. For `fEval_refines`,
      `finalMsm_refines` and `opening_refines` (`Opening/`, the hypothesis `hfit`). -/
  proofEnd : p.layout.numInstanceCptr < 2 ^ 256
  /-- **The interpreter's memory and program are well-formed**: every instruction reads and writes
      inside its regions. For `QSetting.wf`: `quotient_refines` (`Quotient/Block.lean`). -/
  wf : Midfall.Ir.Qvm.wf Q.cfg Q.prog = true
  /-- **The four helpers of the transcript** are in the table of functions, with their bodies. For
      `transcript_refines` (`TrCtx.helpers`) and `transcript_words`
      (`Garbage/TranscriptWords.lean`). -/
  transcriptHelpers : TranscriptHelpers A.ctx p.transcript.transcriptMptr
  /-- **The helpers of the accumulator's check.** For `acc_refines`
      (`Accumulator/Refines.lean`). -/
  accHelpers : AccHelpers A.ctx p
  /-- **`batch_invert`.** For `lagrange_refines` (`Lagrange/Refines.lean`). -/
  batchInvert : A.ctx.F.lookup "batch_invert" =
    some (PFn.sig (Midfall.Ir.batchInvertPF (p.lagrange.batchAt 0))).2
  /-- **`scalar_inv`.** For `fEval_refines` and `opening_refines` (`Opening/`). -/
  scalarInv : A.ctx.F.lookup "scalar_inv" = some (siSig p.invFrame).2
  /-- **`ec_pairing`.** For `verdict_refines` (`Opening/PairVerdict.lean`). -/
  ecPairing : A.ctx.F.lookup "ec_pairing" = some (Midfall.Ir.ecPairingPF p.pairing 0 0 0).sig.2
  /-- **The helpers of the quotient block**, those of the three that it calls. For
      `QSetting.helpers`: `quotient_refines`. -/
  quotHelpers : ∀ f ∈ Q.helpers, A.ctx.F.lookup f.name = some (PFn.sig f).2

/-! ### The memory -/

section Facts
variable {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
  {Q : QuotientBlock} {codehash : ℕ} {A : Artifacts}

/-- **The contract's memory ends below `2^32`**, in every assembled contract.

    Strategy: the region `inv` ends there, except that a region is a number of whole words; both
    its ends are multiples of 32 (`mainMap_ok`), so nothing is lost. A layout has every region below
    `2^32`. -/
theorem traceMptr_lt (hA : Assembled H I z p c Q codehash A) : p.layout.traceMptr < 2 ^ 32 := by
  have hb := A.ctx.L.bounded "inv"
  rw [hA.inv] at hb
  have hm := Midfall.Proofs.Lowering.mainMap_ok p.layout (Nat.le_add_right 2 _)
  unfold Midfall.Ir.MainMap.ok at hm
  simp only [Bool.and_eq_true, List.all_cons, beq_iff_eq] at hm
  obtain ⟨-, -, -, -, -, h1, -, -, -, h2, -⟩ := hm
  change p.layout.selectorAccMptr % 32 = 0 at h1
  change p.layout.traceMptr % 32 = 0 at h2
  change p.layout.selectorAccMptr +
    32 * ((p.layout.traceMptr - p.layout.selectorAccMptr) / 32) < 2 ^ 32 at hb
  omega

/-! ### The proof of the facts -/

/-- The context of an assembled contract is its layout with the table of the plan's helpers. -/
private theorem context_eq (hA : Assembled H I z p c Q codehash A) :
    A.ctx = ⟨A.ctx.L, Midfall.Gen.partsFns (p.main codehash c.certHash Q).parts⟩ := by
  rw [← hA.fns]

/-- **An assembled contract has all facts of `RunFacts`.** Hypotheses: `hA`, the artifacts are the
    assembly of the plan; `hQ`, the quotient's part is the planner's, with the steps `D`. -/
theorem runFacts {D : QSteps} (hA : Assembled H I z p c Q codehash A) (hQ : QuotOf p Q D) :
    RunFacts I A p Q D := by
  have hc := checked_of_plan hA.plan
  have hm := traceMptr_lt hA
  have hcd := calldata_bound hA
  have hn : p.ni = I.ni := by rw [← hc.input]; rfl
  have hcom : 0 < (p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).size := by
    rw [hc.input]
    exact hc.key.commitment
  have hw : Midfall.Ir.Qvm.wf Q.cfg Q.prog = true :=
    wf_of_plan (vk := p.input.vk)
      ⟨⟨I, z, hA.plan⟩, hQ, rfl, rfl, by rw [hc.input]; exact hc.permutation⟩ hm hcom
  exact
    { quot := hQ
      input := hc.input
      numInstances := hn
      ni := by
        have h1 : I.ni ≤ Midfall.Gen.lagrangeWords I.vk I.ni := by
          unfold Midfall.Gen.lagrangeWords; omega
        have h2 : Midfall.Gen.lagrangeRoom = 175 := rfl
        have h3 := hc.table
        omega
      cut := by rw [hc.input]; rfl
      phases := phasesFit_of hA.plan
      commitment := hcom
      memory := hm
      lagr := lagrFits_of_plan hA.plan
      tableEnd := lagrange_bound hA
      calldataEnd := hcd
      proofEnd := by
        have h : p.layout.instanceCptr = p.layout.numInstanceCptr + 32 := rfl
        omega
      wf := hw
      transcriptHelpers := by
        rw [context_eq hA]; exact transcriptHelpers_main _ (p.main codehash c.certHash Q)
      accHelpers := by rw [context_eq hA]; exact accHelpers_table _ p codehash c.certHash Q
      batchInvert := by rw [hA.fns]; exact batchInvert_table p codehash c.certHash Q
      scalarInv := by rw [hA.fns]; rfl
      ecPairing := by rw [hA.fns]; rfl
      quotHelpers := by
        rw [hA.fns]
        exact Midfall.Proofs.Coverage.quot_lookup (p.main codehash c.certHash Q) _ hQ.helpers }

end Facts

/-- **The facts, from `Generated`**: the form for a proof that has the generator's success as the
    hypothesis `Generated`, as those of `Midfall/Proofs/Algebra/Main.lean` do. -/
theorem Generated.facts {H : Halo2.Hash} {I : GenInput} {A : Artifacts} {z : QuotientSizes}
    {p : Plan} {c : QuotientCode} {Q : QuotientBlock} {codehash : ℕ}
    (hG : Generated H I A z p c Q codehash) : ∃ D : QSteps, RunFacts I A p Q D :=
  have ⟨D, hQ⟩ := hG.quot
  ⟨D, runFacts hG.assembled hQ⟩

/-! ### The typed key -/

section Typed
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]

/-- **What the generator's success says about the typed key** `vk` and the setup `params`, whose
    encodings it read. The other arguments are those of `RunFacts`; `E` has the codec of the points
    of the first group, `c₂` is that of the second. -/
structure TypedFacts (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (I : GenInput) (A : Artifacts)
    (p : Plan) (Q : QuotientBlock) (D : QSteps) (vk : VerifyingKey (Fr r) G₁)
    (params : ParamsVerifierKZG G₁ G₂) : Prop where
  /-- **The setting of the quotient block**: the planner's results for the typed key, the
      well-formed program, the helpers. For `quotient_refines` and all theorems of `Quotient/`. -/
  setting : QSetting A.ctx p vk Q D
  /-- The key of the plan is the typed key with every commitment encoded. For `QRef.encoded`
      (`QuotientQueries.lean`). -/
  encoded : p.input.vk = vk.mapG E.g1.toEip
  /-- **The facts of the key that the transcript needs.** For `run_ok` and `mirror`
      (`TranscriptV.lean`), and `QRef.key`. -/
  trace : TraceKey vk (Features.of I.render) p.protocol
  /-- **The kinds of the plan's messages are the schedule of the Reference.** For
      `transcript_total` (`TranscriptV.lean`), the good path and garbage. -/
  kinds : planKinds p = schedule vk (Features.of I.render)
  /-- **The number of point sets does not depend on the challenge.** For `schedRead_schedule`
      (`Schedule/Facts.lean`). -/
  pointSets : PointSetsFixed vk (Features.of I.render)
  /-- The key's barycentric weight is the inverse of its number of rows. For `QRef.weight`, and with
      `p.lagrange.k = vk.domain.k` for `lagrange_values`. -/
  weight : vk.domain.barycentricWeight = ((2 ^ vk.domain.k : ℕ) : Fr r)⁻¹
  /-- The key has the plan's number of fixed commitments (`PlanError.keyShape`). For the chain of
      the sections (`ChainFacts.fixed`): the relation on the key's commitments. -/
  fixed : vk.fixedCommitments.size = p.protocol.fixedColumns
  /-- And of permutation commitments (`PlanError.countsAgree`). For `ChainFacts.perm`. -/
  perm : vk.permutation.commitments.size = p.protocol.permColumns
  /-- **The first point of the setup in the key has 256 bytes** (`PlanError.keyShape`, "size of an
      SRS point"). For `verdict_refines` (`Opening/PairVerdict.lean`, `h1`). -/
  g2Size : (c₂.toEip params.nG2Prepared⁻¹).size = 256
  /-- **And so has the second.** For `verdict_refines` (`h2`). -/
  sG2Size : (c₂.toEip params.sG2Prepared⁻¹).size = 256

/-- **The facts about the typed key.** Hypotheses: `h`, the facts of the run; `hp`, the planner
    accepted the input (`Assembled.plan`); `hd`, the input is the encoding of `vk` and `params`.

    Strategy: the planner checked the raw key. Encoding the commitments changes neither the
    constraint system, nor the domain, nor the number of commitments. -/
theorem typedFacts {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {I : GenInput} {A : Artifacts}
    {z : QuotientSizes} {p : Plan} {Q : QuotientBlock} {D : QSteps} {vk : VerifyingKey (Fr r) G₁}
    {params : ParamsVerifierKZG G₁ G₂} (h : RunFacts I A p Q D) (hp : Plan.of I z = .ok p)
    (hd : Decodes E c₂ I vk params) : TypedFacts E c₂ I A p Q D vk params := by
  have hc := checked_of_plan hp
  have hv : p.input.vk = vk.mapG E.g1.toEip := by rw [h.input, hd.key]
  have hsize := hc.key.srs
  have hfix := hc.key.fixed
  exact
    { setting :=
        { plan := ⟨I, z, hp⟩
          parts := h.quot
          cs := congrArg (·.cs) hv
          deg := congrArg (·.csDegree) hv
          queried := permQueried_of_plan hp hd.key
          wf := h.wf
          helpers := h.quotHelpers }
      encoded := hv
      trace := traceKey_of hp hd.key
      kinds := planKinds_eq_schedule hp hd.key
      pointSets := (pointSetsFixed_mapG vk _ _).mp (hd.key ▸ pointSetsFixed_of_plan hp)
      weight := by
        have hk : p.lagrange.k = vk.domain.k := by
          show p.protocol.k = _
          rw [hc.protocol, hd.key]; rfl
        rw [← hk]; exact weight_of_plan hp hd.key
      fixed := by
        have h1 : vk.fixedCommitments.size = I.vk.fixedCommitments.size := by
          rw [hd.key]; exact (Array.size_map ..).symm
        rw [h1, hfix, hc.protocol]; rfl
      perm := by
        have h1 : vk.permutation.commitments.size = I.vk.permutation.commitments.size := by
          rw [hd.key]; exact (Array.size_map ..).symm
        rw [h1, hc.counts.2.1, hc.protocol]; rfl
      g2Size := by rw [← hd.g2]; exact hsize.1
      sG2Size := by rw [← hd.negSG2, ← hd.sG2]; exact size_g2NegEip hsize.2 }

/-- **All facts, from `Generated` and `Decodes`**: the two structures with the same steps `D`. The
    form that `gen_algebraParts` (`Midfall/Proofs/Algebra/Main.lean`) uses. -/
theorem Generated.typedFacts {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {H : Halo2.Hash}
    {I : GenInput} {A : Artifacts} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
    {Q : QuotientBlock} {codehash : ℕ} {vk : VerifyingKey (Fr r) G₁}
    {params : ParamsVerifierKZG G₁ G₂} (hG : Generated H I A z p c Q codehash)
    (hd : Decodes E c₂ I vk params) :
    ∃ D : QSteps, RunFacts I A p Q D ∧ TypedFacts E c₂ I A p Q D vk params :=
  have ⟨D, h⟩ := hG.facts
  ⟨D, h, Stages.typedFacts h hG.assembled.plan hd⟩

end Typed

/-! ### The environment of a call -/

/-- **In the environment of a call `keccak256` is the hash function `H`**, by definition. For
    `transcript_refines` (`TrCtx.keccak`) and `batch_refines` (`Opening/PairBatch.lean`), in the
    chain of the sections. -/
theorem keccakIs_callEnv (W : YulSemantics.EVM.ExecEnv) (H : Halo2.Hash)
    (v : YulSemantics.EVM.U256) (cd : Bytes) : KeccakIs (callEnv W H v cd) H := fun _ => rfl

end Midfall.Proofs.Algebra.Stages
