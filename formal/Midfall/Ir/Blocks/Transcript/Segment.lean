import Midfall.Ir.Blocks.Transcript.Absorb
import Midfall.Ir.Blocks.Transcript.Plan
import Midfall.Ir.Blocks.Transcript.Reads
import Midfall.Ir.Blocks.Comments.Transcript

/-!
# Midfall.Ir.Blocks.Transcript.Segment: the transcript segment as a function of its plan

## Purpose
The whole transcript segment of the verifier, from the banner "Transcript: VK digest + instances
+ proof" to the parser's closing checks, as a list of decorated code values computed from a plan
record (`TranscriptPlan`): the builders of `Absorb` and `Reads`, in the template's order, with
the blank lines and section comments of `TranscriptProofParser.yul` between them, a fold over the
user phases and one over the lookups. The text test prints it for the Nightfall record and
compares it with the deployed contract, lines 899–1232. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Transcript`; the code
refers to them by name.

## Main definitions
* `withPre t cs`: the trivia `t` before the first statement of `cs`.
* `namedSqPC p cn k w`: a squeeze into the named challenge `k` words after `THETA_MPTR`.
* `userSqPC p j off w`: a user-phase challenge squeeze into `add(CHALLENGE_MPTR, 32 off)`.
* `phasesPC`, `phasesEnd`: the user phases (advice loop, then the phase's challenges), and the
  transcript word after them.
* `lookupsPC`: per lookup, the helper loop and the accumulator read.
* `transcriptPC p`: **the segment**.

Annotations (not printed): transcript words count from the cursor (`tr[0]` is the digest, or the
reseed after a squeeze); everything the segment leaves for later blocks (challenges, commitments,
evaluations, the calldata position of the `q_eval`s) is in the region `data`, at the index `dIx` of
its address (`Midfall.Ir.Blocks.Regions`).

For the Nightfall record (1 phase, 2 lookups with one helper each, 1 trashcan) the segment
prints, section by section: banner and digest; identity; instance block; proof-read preamble;
`---- User phase 1 ----` and its loop; `theta`; multiplicities; `beta`, `gamma`; permutation
products; `lookup 0`, `lookup 1`; `trash_challenge`; trashcans; `y`; quotient limbs; `x`;
evaluations; `x1`, `x2`; `f_com`; `x3` and its mask; `q_evals`; `x4`; `pi`; the two checks.

## Main statements
None (definitions only). The segment's erasure is the concatenation of its builders' erasures
(`toACodeL_append`); the text test checks its print.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text"), §6; template
`proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul` (the whole
file; its `{%-` tags decide which blank lines survive, see the comments in `transcriptPC`);
deployed contract lines 899–1232.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- The trivia `t` before the first statement of `cs` (nothing if `cs` is empty). -/
def withPre (t : List Trivia) : List PCode → List PCode
  | [] => []
  | c :: cs => .pre t c :: cs

/-- The squeeze into the named challenge `k` words after `THETA_MPTR` (the constant `cn`),
    hashing the `w` transcript words before it. Prints `buf_len := squeeze_to(buf_len, cn)`. -/
def namedSqPC (p : TranscriptPlan) (cn : String) (k w : Nat) : PCode :=
  sqCallPC (pn cn (p.chAt k)) p.transcriptMptr w (p.chIdx k) .data

/-- The user-phase challenge `j` of a phase, at word `off` under `CHALLENGE_MPTR`, hashing `w`
    words, with the template's comment (`TranscriptProofParser.yul:123-128`). The comment's
    "for phase N" is the template's `loop.index` inside the inner loop `for j`, so Askama prints
    the inner loop's 1-based index `j + 1`, not the phase's (askama_derive 0.12.5,
    `src/generator.rs:641`, `1423-1425`): the builder prints what the generator prints. For
    `j = 1`, `off = 1` it prints

    ```
    // User-phase challenge 1 for phase 2. The
    // challenge slots are contiguous under CHALLENGE_MPTR, but each
    // phase owns a generated offset.
    buf_len := squeeze_to(buf_len, add(CHALLENGE_MPTR, 0x20))
    ``` -/
def userSqPC (p : TranscriptPlan) (j off w : Nat) : PCode :=
  .pre (Comments.Transcript.userChallenge j)
    (sqCallPC (padd (pn "CHALLENGE_MPTR" p.challengeMptr) (ph (32 * off))) p.transcriptMptr w off
      .data)

/-- The user phases from phase `k + 1` on (`TranscriptProofParser.yul:105-129`): each phase's
    advice loop (transcript words from `tw`, advice words from `a`), then its challenges. After a
    challenge the cursor is back at word 1. -/
def phasesPC (p : TranscriptPlan) : Nat → Nat → Nat → List UserPhase → List PCode
  | _, _, _, [] => []
  | k, tw, a, u :: rest =>
      advLoopPC (k + 1) u.adviceCount tw a .data ::
      ((List.range u.numChallenges).map fun j =>
        userSqPC p j (u.challengeOffset + j)
          (if j = 0 then tw + 4 * u.adviceCount else 1)) ++
      phasesPC p (k + 1) (if u.numChallenges = 0 then tw + 4 * u.adviceCount else 1)
        (a + 4 * u.adviceCount) rest

/-- The transcript word after the user phases, from word `tw`. -/
def phasesEnd : Nat → List UserPhase → Nat
  | tw, [] => tw
  | tw, u :: rest =>
      phasesEnd (if u.numChallenges = 0 then tw + 4 * u.adviceCount else 1) rest

/-- The lookups from lookup `i` on (`TranscriptProofParser.yul:204-229`): each lookup's helper
    loop (transcript words from `tw`, words of `data` from `h`) and its accumulator read (words of
    `data` from `z`). The helper loop is printed even when the lookup has no helper. -/
def lookupsPC : Nat → Nat → Nat → Nat → List Nat → List PCode
  | _, _, _, _, [] => []
  | i, tw, h, z, n :: rest =>
      g1LoopPC (Comments.Transcript.lookupHelpers i n) "lookup_helper_walk" .data [] n tw h ::
      g1ReadPC (Comments.Transcript.lookupAcc i) []
        (pv "lookup_z_walk") (some "lookup_z_walk") .data (tw + 4 * n) z ++
      lookupsPC (i + 1) (tw + 4 * n + 4) (h + 4 * n) (z + 4) rest

/-- **The transcript segment** for the plan `p`. Blank lines: the template's `{%- … %}` tags
    strip the blank line before every optional section (multiplicities, permutation products,
    lookups, trashcans, the `x3` mask) and every gas checkpoint, and keep the one after them, so
    the blank lines are exactly those printed here, whatever the counts. -/
def transcriptPC (p : TranscriptPlan) : List PCode :=
  -- Transcript words: digest 0, identity 1–4, count 5, instances 6 …
  let t0 := 6 + p.numInstances
  let nL := p.numLookups
  let nP := p.numPermutationZs
  let nT := p.numTrashcans
  headPC p.vkDigestMptr p.transcriptMptr ++
  [.pre [.blank] (idAbsorbPC 1),
   .pre [.blank] (instBlockPC p.numInstances p.instanceCptr 5)] ++
  withPre [.blank] (proofCursorPC p.proofCptr p.commsMptrBase) ++
  phasesPC p 0 t0 (p.dIx p.commsMptrBase) p.userPhases ++
  [.pre Comments.Transcript.theta
     (namedSqPC p "THETA_MPTR" 0 (phasesEnd t0 p.userPhases))] ++
  (if nL = 0 then [] else
    [.pre Comments.Transcript.multiplicities
       (.letE "lookup_m_walk" (pn "LOOKUP_M_COMMS_MPTR_BASE" p.lookupMBase)),
     g1LoopPC [] "lookup_m_walk" .data [] nL 1 (p.dIx p.lookupMBase)]) ++
  [.pre Comments.Transcript.betaGamma
     (namedSqPC p "BETA_MPTR" 1 (1 + 4 * nL)),
   namedSqPC p "GAMMA_MPTR" 2 1] ++
  (if nP = 0 then [] else
    [.pre Comments.Transcript.permZ
       (.letE "perm_z_walk" (pn "PERM_Z_COMMS_MPTR_BASE" p.permZBase)),
     g1LoopPC [] "perm_z_walk" .data [] nP 1 (p.dIx p.permZBase)]) ++
  (if nL = 0 then [] else
    [.pre Comments.Transcript.lookups
       (.letE "lookup_helper_walk" (pn "LOOKUP_HELPER_COMMS_MPTR_BASE" p.lookupHelperBase)),
     .letE "lookup_z_walk" (pn "LOOKUP_Z_COMMS_MPTR_BASE" p.lookupZBase)] ++
    lookupsPC 0 (1 + 4 * nP) (p.dIx p.lookupHelperBase) (p.dIx p.lookupZBase) p.lookupHelpers) ++
  [.pre Comments.Transcript.trash
     (namedSqPC p "TRASH_CHALLENGE_MPTR" 3 (1 + 4 * nP + 4 * (p.totalHelpers + nL)))] ++
  (if nT = 0 then [] else
    [.pre Comments.Transcript.trashcans
       (.letE "trashcan_walk" (pn "TRASHCAN_COMMS_MPTR_BASE" p.trashcanBase)),
     g1LoopPC [] "trashcan_walk" .data [] nT 1 (p.dIx p.trashcanBase)]) ++
  [.pre Comments.Transcript.y
     (namedSqPC p "Y_MPTR" 4 (1 + 4 * nT)),
   .pre Comments.Transcript.quotient
     (.letE "quotient_walk" (pn "QUOTIENT_LIMB_COMMS_MPTR_BASE" p.quotientBase)),
   g1LoopPC [] "quotient_walk" .data [] p.numQuotients 1 (p.dIx p.quotientBase),
   .pre Comments.Transcript.x
     (namedSqPC p "X_MPTR" 5 (1 + 4 * p.numQuotients)),
   .pre Comments.Transcript.evaluations
     (.block [.letE "eval_buf" (pn "REVERSED_EVALS_MPTR" p.reversedEvalsMptr),
       frLoopPC Comments.Transcript.evalCanonical true p.numEvals 1 (p.dIx p.reversedEvalsMptr)
         .data]),
   .pre Comments.Transcript.x1x2
     (namedSqPC p "X1_MPTR" 6 (1 + p.numEvals)),
   namedSqPC p "X2_MPTR" 7 1] ++
  g1ReadPC Comments.Transcript.fCom [] (pn "F_COM_MPTR" p.fComMptr) none .data 1
    (p.dIx p.fComMptr) ++
  [.pre Comments.Transcript.x3 (namedSqPC p "X3_MPTR" 8 5)] ++
  (if p.truncatedChallenges then [x3MaskPC (p.chAt 8) (p.chIdx 8) .data] else []) ++
  [.pre Comments.Transcript.qEvals
     (.store (pn "Q_EVAL_CPTR_MPTR" p.qEvalCptrMptr) .data (p.dIx p.qEvalCptrMptr)
       (pv "proof_cptr")),
   frLoopPC Comments.Transcript.qEvalCanonical false p.numPointSets 1 0,
   .pre Comments.Transcript.x4
     (namedSqPC p "X4_MPTR" 9 (1 + p.numPointSets))] ++
  g1ReadPC Comments.Transcript.pi [] (pn "PI_MPTR" p.piMptr) none .data 1 (p.dIx p.piMptr) ++
  withPre [.blank] (closePC p.numInstanceCptr)

end Midfall.Ir
