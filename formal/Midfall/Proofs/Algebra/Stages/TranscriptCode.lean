import Midfall.Gen.Main
import Midfall.Proofs.Algebra.Stages.TranscriptRel

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptCode: the transcript section, cut into its parts

## Purpose
The transcript section of the contract (`Midfall.Ir.transcriptPC`) is one list of about sixty
statements. This file cuts it where the typed walk has its steps, proves that the parts together are
the section, and defines what each part leaves in memory. The files of `Stages/Transcript/` have one
statement for each part. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `headCode`, `phasesCode`, `squeezeCode`, `pointsCode`, `lookupsCode`, `evalsCode`, `pointCode`,
  `x3Code`, `qEvalsCode`, `closeCode`: the parts, comments dropped. A part that declares a walk
  variable contains every use of it.
* `traceCode`, `algebraCode`, `openCode`: the parts of `traceT`, `algebraT` and `openT`.
* `TrCtx`: **what every part needs of its context**.
* `TrW`, `DataW`: "a word of the buffer", "a word of these in `data`"; `traceW`, `algebraW`,
  `openW`: the slots that the three large parts write.
* `PtsAt`, `WordsAt`, `LookupsAt`: a list of points, of field elements, and the lookups' points, in
  the region `data`.
* `BodyAt`, `OpenAt`: what the two halves of the walk leave.
* `PhasesFit`: each phase has its list of challenges.

## Main statements
* `transcript_code`: the section is the parts in sequence.
* `transcriptHelpers_main`: the main block has the four helper functions.

## Proof strategy
`transcript_code`: `toACodeL` distributes over `++` and `if`; the rest is `rfl`, because comments
are not part of the erased code.

## Assumptions
None.

## Not covered
The meaning of the parts: `Stages/Transcript/Walks.lean`, `Head.lean`, `Phases.lean`,
`Lookups.lean` and `Parts.lean`.

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean`; template
`templates/partials/verifier/TranscriptProofParser.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir
open Midfall.Gen (Plan ProtocolPlan ThetaSlot MainPlan partsFns)

/-! ### The parts of the code -/

section Code
variable (tp : TranscriptPlan)

/-- The key's digest, the committed instance, the public inputs, and `proof_cptr`. -/
def headCode : List ACode :=
  toACodeL (headPC tp.vkDigestMptr tp.transcriptMptr ++
    [idAbsorbPC 1, instBlockPC tp.numInstances tp.instanceCptr 5,
     .letE "proof_cptr" (pn "PROOF_CPTR" tp.proofCptr)])

/-- The user phases, with their walk. -/
def phasesCode : List ACode :=
  toACodeL (.letE "advice_walk" (pn "ADVICE_COMMS_MPTR_BASE" tp.commsMptrBase) ::
    phasesPC tp 0 (6 + tp.numInstances) (tp.dIx tp.commsMptrBase) tp.userPhases)

/-- The squeeze of the named challenge number `k`, after `w` words. -/
def squeezeCode (cn : String) (k w : ℕ) : List ACode := toACodeL [namedSqPC tp cn k w]

/-- A section of `n` points: the walk `wk` from the address `base`, and the loop. -/
def pointsCode (wk cn : String) (base n w : ℕ) : List ACode :=
  toACodeL [.letE wk (pn cn base), g1LoopPC [] wk "data" [] n w (tp.dIx base)]

/-- The lookups' helpers and running sums, with their two walks. -/
def lookupsCode : List ACode :=
  toACodeL (.letE "lookup_helper_walk" (pn "LOOKUP_HELPER_COMMS_MPTR_BASE" tp.lookupHelperBase) ::
    .letE "lookup_z_walk" (pn "LOOKUP_Z_COMMS_MPTR_BASE" tp.lookupZBase) ::
    lookupsPC 0 (1 + 4 * tp.numPermutationZs) (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase)
      tp.lookupHelpers)

/-- The evaluations. -/
def evalsCode : List ACode :=
  toACodeL [.block [.letE "eval_buf" (pn "REVERSED_EVALS_MPTR" tp.reversedEvalsMptr),
    frLoopPC [] true tp.numEvals 1 (tp.dIx tp.reversedEvalsMptr) "data"]]

/-- One point, copied to the address `a`. -/
def pointCode (cn : String) (a w : ℕ) : List ACode :=
  toACodeL (g1ReadPC [] [] (pn cn a) none "data" w (tp.dIx a))

/-- The squeeze of `x3` and, with truncated challenges, its mask. -/
def x3Code : List ACode :=
  squeezeCode tp "X3_MPTR" 8 5 ++
    if tp.truncatedChallenges then toACodeL [x3MaskPC (tp.chAt 8) (tp.chIdx 8) "data"] else []

/-- The position of the evaluations at `x3`, and their loop. -/
def qEvalsCode : List ACode :=
  toACodeL [.store (pn "Q_EVAL_CPTR_MPTR" tp.qEvalCptrMptr) "data" (tp.dIx tp.qEvalCptrMptr)
      (pv "proof_cptr"),
    frLoopPC [] false tp.numPointSets 1 0]

/-- The two closing checks. -/
def closeCode : List ACode := toACodeL (closePC tp.numInstanceCptr)

/-- The parts from the user phases to `y`. -/
def traceCode : List ACode :=
  phasesCode tp ++
    (squeezeCode tp "THETA_MPTR" 0 (phasesEnd (6 + tp.numInstances) tp.userPhases) ++
    ((if tp.numLookups = 0 then [] else pointsCode tp "lookup_m_walk" "LOOKUP_M_COMMS_MPTR_BASE"
      tp.lookupMBase tp.numLookups 1) ++
    (squeezeCode tp "BETA_MPTR" 1 (1 + 4 * tp.numLookups) ++ (squeezeCode tp "GAMMA_MPTR" 2 1 ++
    ((if tp.numPermutationZs = 0 then [] else pointsCode tp "perm_z_walk" "PERM_Z_COMMS_MPTR_BASE"
      tp.permZBase tp.numPermutationZs 1) ++
    ((if tp.numLookups = 0 then [] else lookupsCode tp) ++
    (squeezeCode tp "TRASH_CHALLENGE_MPTR" 3
      (1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups)) ++
    ((if tp.numTrashcans = 0 then [] else pointsCode tp "trashcan_walk" "TRASHCAN_COMMS_MPTR_BASE"
      tp.trashcanBase tp.numTrashcans 1) ++
    squeezeCode tp "Y_MPTR" 4 (1 + 4 * tp.numTrashcans)))))))))

/-- The parts from the quotient's limbs to the last evaluation. -/
def algebraCode : List ACode :=
  pointsCode tp "quotient_walk" "QUOTIENT_LIMB_COMMS_MPTR_BASE" tp.quotientBase tp.numQuotients 1 ++
    (squeezeCode tp "X_MPTR" 5 (1 + 4 * tp.numQuotients) ++ evalsCode tp)

/-- The parts of the opening argument. -/
def openCode : List ACode :=
  squeezeCode tp "X1_MPTR" 6 (1 + tp.numEvals) ++ (squeezeCode tp "X2_MPTR" 7 1 ++
    (pointCode tp "F_COM_MPTR" tp.fComMptr 1 ++ (x3Code tp ++ (qEvalsCode tp ++
    (squeezeCode tp "X4_MPTR" 9 (1 + tp.numPointSets) ++ pointCode tp "PI_MPTR" tp.piMptr 1)))))

/-- `toACodeL` of a choice. -/
private theorem toACodeL_ite (c : Prop) [Decidable c] (a b : List PCode) :
    toACodeL (if c then a else b) = if c then toACodeL a else toACodeL b := by split <;> rfl

/-- **The section is its parts, in sequence.** No condition on the plan. -/
theorem transcript_code : toACodeL (transcriptPC tp) =
    headCode tp ++ (traceCode tp ++ (algebraCode tp ++ (openCode tp ++ closeCode tp))) := by
  unfold transcriptPC
  simp only [toACodeL_append, toACodeL_ite, List.append_assoc, x3Code, traceCode, algebraCode,
    openCode]
  rfl

end Code

/-! ### The context -/

/-- **What every part needs of its context.** The third field is about the encoding of points: with
    it `common_uncompressed_g1` accepts every point of an encoding. The fourth follows from the size
    of the calldata, which is below `2^256` for every call (`Call.size_lt`). -/
structure TrCtx {G : Type} [Group G] (g1 : G1Codec G) (H : Halo2.Hash) (C : Ctx) (env : ExecEnv)
    (tp : TranscriptPlan) : Prop where
  /-- The four helper functions. -/
  helpers : TranscriptHelpers C tp.transcriptMptr
  /-- `keccak256` is `H`. -/
  keccak : KeccakIs env H
  /-- The laws of the point codec. -/
  codec : G1CodecLaws g1
  /-- No calldata address overflows. -/
  fits : tp.instanceCptr + 32 * tp.numInstances < 2 ^ 256
  /-- The number of public inputs is in front of them. -/
  order : tp.numInstanceCptr + 32 = tp.instanceCptr

/-- **The main block has the four helper functions**: the first helpers of its table. No condition
    on the plan. -/
theorem transcriptHelpers_main (L : Layout) (P : MainPlan) :
    TranscriptHelpers ⟨L, partsFns P.parts⟩ P.transcript.transcriptMptr :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Slots -/

/-- The first `t` words of the transcript buffer. -/
def TrW (t : ℕ) (k : Slot) : Prop := ∃ j < t, k = .mem "tr" j

/-- The `n` words of `data` from word `i` on. -/
def DataW (i n : ℕ) (k : Slot) : Prop := ∃ j < n, k = .mem "data" (i + j)

/-- **What the walk up to `y` writes**: the buffer; the user phases' challenges and the first five
    named ones; the commitments before the limbs, which are in one piece. -/
def traceW (tp : TranscriptPlan) (k : Slot) : Prop :=
  (∃ t ∈ phaseTops (6 + tp.numInstances) tp.userPhases ++ [1, 1 + 4 * tp.numLookups,
      1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups),
      1 + 4 * tp.numTrashcans], TrW t k) ∨
    DataW 0 tp.numUserChallenges k ∨ DataW (tp.chIdx 0) 5 k ∨
    DataW (tp.dIx tp.commsMptrBase) (4 * (tp.totalAdvices + tp.numLookups + tp.numPermutationZs +
      tp.totalHelpers + tp.numLookups + tp.numTrashcans)) k

/-- **What the walk from the limbs to the last evaluation writes**: the buffer, `x`, the limbs, the
    evaluations. -/
def algebraW (tp : TranscriptPlan) (k : Slot) : Prop :=
  (∃ t ∈ [1 + 4 * tp.numQuotients, 1 + tp.numEvals], TrW t k) ∨ DataW (tp.chIdx 5) 1 k ∨
    DataW (tp.dIx tp.quotientBase) (4 * tp.numQuotients) k ∨
    DataW (tp.dIx tp.reversedEvalsMptr) tp.numEvals k

/-- **What the reads of the opening argument write**: the buffer, `x1` to `x4`, `f_com`, `pi`, the
    position of the evaluations at `x3`. -/
def openW (tp : TranscriptPlan) (k : Slot) : Prop :=
  (∃ t ∈ [5, 1 + tp.numPointSets], TrW t k) ∨ DataW (tp.chIdx 6) 4 k ∨
    DataW (tp.dIx tp.fComMptr) 4 k ∨ DataW (tp.dIx tp.piMptr) 4 k ∨
    DataW (tp.dIx tp.qEvalCptrMptr) 1 k

/-! ### Lists in memory -/

section Lists
variable {G : Type}

/-- The points `l`, four words each, from word `i` of `data` on. -/
def PtsAt [One G] (g1 : G1Codec G) (i : ℕ) (l : List G) (σ : Store) : Prop :=
  ∀ k < l.length, RepPt g1 "data" (i + 4 * k) (l.getD k 1) σ

/-- The field elements `l`, one word each, from word `i` of `data` on. -/
def WordsAt (i : ℕ) (l : List (Fr r)) (σ : Store) : Prop :=
  ∀ k < l.length, σ (.mem "data" (i + k)) = wd (l.getD k 0)

/-- **The points of the lookups**, where `l` is the list in reading order: for each lookup its
    helpers and then its running sum. In memory the helpers of all lookups are together, from word
    `h` on, and the running sums from word `z` on. `ns` are the numbers of helpers. -/
def LookupsAt [One G] (g1 : G1Codec G) (h z : ℕ) (ns : List ℕ) (l : List G) (σ : Store) : Prop :=
  ∀ i < ns.length,
    (∀ j < ns.getD i 0, RepPt g1 "data" (h + 4 * ((ns.take i).sum + j))
      (l.getD ((ns.take i).sum + i + j) 1) σ) ∧
    RepPt g1 "data" (z + 4 * i) (l.getD ((ns.take (i + 1)).sum + i) 1) σ

/-- **What the walk up to `y` leaves** (`traceT`): the points by section, each section at its base,
    the challenges of the user phases, and five named challenges. -/
def TraceAt [One G] (g1 : G1Codec G) (tp : TranscriptPlan) (a : FirstReads (Fr r) G) (σ : Store) :
    Prop :=
  ∃ adv ms zs lk ts, a.pts = adv ++ ms ++ zs ++ lk ++ ts ∧
    adv.length = tp.totalAdvices ∧ ms.length = tp.numLookups ∧
    zs.length = tp.numPermutationZs ∧ lk.length = tp.totalHelpers + tp.numLookups ∧
    ts.length = tp.numTrashcans ∧ a.user.length = tp.numUserChallenges ∧
    PtsAt g1 (tp.dIx tp.commsMptrBase) adv σ ∧ PtsAt g1 (tp.dIx tp.lookupMBase) ms σ ∧
    PtsAt g1 (tp.dIx tp.permZBase) zs σ ∧
    LookupsAt g1 (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase) tp.lookupHelpers lk σ ∧
    PtsAt g1 (tp.dIx tp.trashcanBase) ts σ ∧ WordsAt 0 a.user σ ∧
    WordsAt (tp.chIdx 0) [a.theta, a.beta, a.gamma, a.trash, a.y] σ

/-- **What the first half leaves** (`bodyT`): the walk up to `y`, the limbs, `x` and the
    evaluations. -/
def BodyAt [One G] (g1 : G1Codec G) (tp : TranscriptPlan) (a : FirstReads (Fr r) G) (σ : Store) :
    Prop :=
  ∃ t limbs, TraceAt g1 tp t σ ∧
    a = { t with pts := t.pts ++ limbs, x := a.x, evals := a.evals } ∧
    limbs.length = tp.numQuotients ∧ a.evals.length = tp.numEvals ∧
    PtsAt g1 (tp.dIx tp.quotientBase) limbs σ ∧ σ (.mem "data" (tp.chIdx 5)) = wd a.x ∧
    WordsAt (tp.dIx tp.reversedEvalsMptr) a.evals σ

/-- The evaluations at `x3` are in the calldata from byte `o` on, and memory has `o`. -/
def QEvalsAt (env : ExecEnv) (tp : TranscriptPlan) (o : ℕ) (l : List (Fr r)) (σ : Store) : Prop :=
  σ (.mem "data" (tp.dIx tp.qEvalCptrMptr)) = BitVec.ofNat 256 o ∧
    ∀ i < l.length, wordFrom env.calldata (o + 32 * i) = wd (l.getD i 0)

/-- **What the opening argument's reads leave** (`openT`). The evaluations at `x3` are followed by
    one point, `pi`, and then the number of public inputs. -/
def OpenAt (g1 : G1Codec G) (env : ExecEnv) (tp : TranscriptPlan) (b : OpenReads (Fr r) G)
    (σ : Store) : Prop :=
  WordsAt (tp.chIdx 6) [b.x1, b.x2, b.x3, b.x4] σ ∧
    RepPt g1 "data" (tp.dIx tp.fComMptr) b.fCom σ ∧ RepPt g1 "data" (tp.dIx tp.piMptr) b.pi σ ∧
    b.qEvals.length = tp.numPointSets ∧
    QEvalsAt env tp (tp.numInstanceCptr - 128 - 32 * tp.numPointSets) b.qEvals σ

end Lists

/-! ### The shape of the plan -/

/-- **Each phase has its list of challenges.** True of every plan of a key: both lists are made from
    the key's list of phases (`ProtocolPlan.ofKey`). -/
def PhasesFit (p : Plan) : Prop :=
  p.protocol.advicePhases.length = p.protocol.challengePhases.length

/-- The offset of each phase's challenges is the number of challenges before it. -/
def OffsetsFrom : ℕ → List UserPhase → Prop
  | _, [] => True
  | n, u :: us => u.challengeOffset = n ∧ OffsetsFrom (n + u.numChallenges) us

end Midfall.Proofs.Algebra.Stages
