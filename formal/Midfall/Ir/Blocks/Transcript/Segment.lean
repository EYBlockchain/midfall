import Midfall.Ir.Blocks.Transcript.Absorb
import Midfall.Ir.Blocks.Transcript.Plan
import Midfall.Ir.Blocks.Transcript.Reads

/-!
# Midfall.Ir.Blocks.Transcript.Segment: the transcript segment as a function of its plan

## Purpose
The whole transcript segment of the verifier, from the banner "Transcript: VK digest + instances
+ proof" to the parser's closing checks, as a list of decorated code values computed from a plan
record (`TranscriptPlan`): the builders of `Absorb` and `Reads`, in the template's order, with
the blank lines and section comments of `TranscriptProofParser.yul` between them, a fold over the
user phases and one over the lookups. The text test prints it for the Nightfall record and
compares it with the deployed contract, lines 899–1232. Layer 2 (`Ir`) of SPEC §5.3.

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
  sqCallPC (pn cn (p.chAt k)) p.transcriptMptr w (p.chIdx k) "data"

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
  .pre [c' s!"User-phase challenge {j} for phase {j + 1}. The",
        c' "challenge slots are contiguous under CHALLENGE_MPTR, but each",
        c' "phase owns a generated offset."]
    (sqCallPC (padd (pn "CHALLENGE_MPTR" p.challengeMptr) (ph (32 * off))) p.transcriptMptr w off
      "data")

/-- The user phases from phase `k + 1` on (`TranscriptProofParser.yul:105-129`): each phase's
    advice loop (transcript words from `tw`, advice words from `a`), then its challenges. After a
    challenge the cursor is back at word 1. -/
def phasesPC (p : TranscriptPlan) : Nat → Nat → Nat → List UserPhase → List PCode
  | _, _, _, [] => []
  | k, tw, a, u :: rest =>
      advLoopPC (k + 1) u.adviceCount tw a "data" ::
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
      g1LoopPC [c' s!"lookup {i}: {n} helper(s) + 1 acc", c' s!"Helper commitments for lookup {i}."]
        "lookup_helper_walk" "data" [] n tw h ::
      g1ReadPC [c' s!"Accumulator commitment for lookup {i}. This is",
                c' "always one G1 when the lookup section is present."] []
        (pv "lookup_z_walk") (some "lookup_z_walk") "data" (tw + 4 * n) z ++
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
  [.pre [.blank, c' "---- theta ----",
         c' "From this point onward the transcript alternates between",
         c' "squeezed challenges and proof commitments exactly as",
         c' "midnight-proofs does in `plonk/verifier.rs`.",
         c' "theta batches lookup input expressions."]
     (namedSqPC p "THETA_MPTR" 0 (phasesEnd t0 p.userPhases))] ++
  (if nL = 0 then [] else
    [.pre [c' "---- multiplicities (one G1 per lookup) ----",
           c' "Lookup multiplicity commitments are absorbed after theta and",
           c' "copied into their own contiguous G1 region."]
       (.letE "lookup_m_walk" (pn "LOOKUP_M_COMMS_MPTR_BASE" p.lookupMBase)),
     g1LoopPC [] "lookup_m_walk" "data" [] nL 1 (p.dIx p.lookupMBase)]) ++
  [.pre [.blank, c' "---- beta, gamma ----",
         c' "beta and gamma are the permutation/lookup randomizers. They are",
         c' "squeezed after lookup multiplicities and before permutation",
         c' "product commitments, matching the native verifier schedule."]
     (namedSqPC p "BETA_MPTR" 1 (1 + 4 * nL)),
   namedSqPC p "GAMMA_MPTR" 2 1] ++
  (if nP = 0 then [] else
    [.pre [c' "---- permutation Z products ----",
           c' "Permutation product commitments are used by the permutation",
           c' "identities in the quotient numerator and later by PCS openings."]
       (.letE "perm_z_walk" (pn "PERM_Z_COMMS_MPTR_BASE" p.permZBase)),
     g1LoopPC [] "perm_z_walk" "data" [] nP 1 (p.dIx p.permZBase)]) ++
  (if nL = 0 then [] else
    [.pre [c' "---- lookup helpers + accumulators (per-lookup) ----",
           c' "Each lookup contributes zero or more helper commitments followed",
           c' "by its lookup accumulator Z commitment. The generated layout keeps",
           c' "helper commitments and accumulator commitments in separate memory",
           c' "regions because the quotient/PCS schedules address them",
           c' "differently."]
       (.letE "lookup_helper_walk" (pn "LOOKUP_HELPER_COMMS_MPTR_BASE" p.lookupHelperBase)),
     .letE "lookup_z_walk" (pn "LOOKUP_Z_COMMS_MPTR_BASE" p.lookupZBase)] ++
    lookupsPC 0 (1 + 4 * nP) (p.dIx p.lookupHelperBase) (p.dIx p.lookupZBase) p.lookupHelpers) ++
  [.pre [.blank, c' "---- trash_challenge ----",
         c' "Midnight squeezes this challenge unconditionally, even when the",
         c' "circuit has no trash arguments.",
         c' "Keeping this squeeze unconditional preserves transcript",
         c' "compatibility across circuits with and without trash columns."]
     (namedSqPC p "TRASH_CHALLENGE_MPTR" 3 (1 + 4 * nP + 4 * (p.totalHelpers + nL)))] ++
  (if nT = 0 then [] else
    [.pre [c' "---- trashcans ----",
           c' "Trashcan commitments are optional, but when present they are",
           c' "absorbed before y so the quotient batching challenge binds them."]
       (.letE "trashcan_walk" (pn "TRASHCAN_COMMS_MPTR_BASE" p.trashcanBase)),
     g1LoopPC [] "trashcan_walk" "data" [] nT 1 (p.dIx p.trashcanBase)]) ++
  [.pre [.blank, c' "---- y ----",
         c' "y batches all quotient identities. Quotient commitments are read",
         c' "only after y is sampled, matching the Rust verifier flow."]
     (namedSqPC p "Y_MPTR" 4 (1 + 4 * nT)),
   .pre [.blank, c' "---- quotient commitment(s) ----",
         c' "Each uncompressed quotient commitment is calldatacopied directly to",
         c' "QUOTIENT_LIMB_COMMS_MPTR_BASE; the Horner fold below reads",
         c' "them back from memory. common_uncompressed_g1 absorbs the",
         c' "128-byte calldata form into the transcript verbatim.", c' "",
         c' "Multi-limb quotient mode reads several Q_i commitments; single-H",
         c' "mode renders this loop with one limb."]
     (.letE "quotient_walk" (pn "QUOTIENT_LIMB_COMMS_MPTR_BASE" p.quotientBase)),
   g1LoopPC [] "quotient_walk" "data" [] p.numQuotients 1 (p.dIx p.quotientBase),
   .pre [.blank, c' "---- x ----",
         c' "x is the main evaluation point. Values read after this point are",
         c' "alleged polynomial evaluations at x or derived PCS openings."]
     (namedSqPC p "X_MPTR" 5 (1 + 4 * p.numQuotients)),
   .pre [.blank, c' "---- evaluations ----",
         c' "Optimisation H3: the off-chain Solidity proof shim rewrites",
         c' "proof scalars into BE calldata words. Spill each decoded eval",
         c' "into REVERSED_EVALS_MPTR in the same iteration we range-check",
         c' "it, so downstream references can use cheap mload.", c' "",
         c' "The Rust verifier conceptually reads evaluations in query order.",
         c' "The lowering plan arranges REVERSED_EVALS_MPTR in the order used",
         c' "by the quotient VM/direct evaluator, hence the generated name."]
     (.block [.letE "eval_buf" (pn "REVERSED_EVALS_MPTR" p.reversedEvalsMptr),
       frLoopPC [c' "Proof evaluation scalars must be canonical Fr elements",
                 c' "before they are absorbed or made available to quotient",
                 c' "reconstruction."] true p.numEvals 1 (p.dIx p.reversedEvalsMptr) "data"]),
   .pre [.blank, c' "---- x1, x2 ----",
         c' "x1 and x2 batch the KZG multi-opening reduction. They are",
         c' "squeezed after all polynomial evaluations are absorbed."]
     (namedSqPC p "X1_MPTR" 6 (1 + p.numEvals)),
   namedSqPC p "X2_MPTR" 7 1] ++
  g1ReadPC [.blank, c' "---- f_com (1 uncompressed G1) ----",
            c' "f_com is the commitment to the batched polynomial used by the PCS",
            c' "multi-open protocol. It is both transcript material and later",
            c' "pairing/MSM input."] [] (pn "F_COM_MPTR" p.fComMptr) none "data" 1
    (p.dIx p.fComMptr) ++
  [.pre [.blank, c' "---- x3 ----", c' "x3 is the PCS evaluation point for f_com."]
     (namedSqPC p "X3_MPTR" 8 5)] ++
  (if p.truncatedChallenges then [x3MaskPC (p.chAt 8) (p.chIdx 8) "data"] else []) ++
  [.pre [.blank, c' "---- q_evals (one Fq per point set) ----",
         c' "q_evals are not spilled into REVERSED_EVALS_MPTR because the PCS",
         c' "emitter reads them as a contiguous calldata range from the saved",
         c' "Q_EVAL_CPTR_MPTR cursor.", c' "",
         c' "Each q_eval is the claimed evaluation for one prepared point set",
         c' "in the KZG multi-open reduction. They are still transcript",
         c' "material and must be range-checked as Fr scalars."]
     (.store (pn "Q_EVAL_CPTR_MPTR" p.qEvalCptrMptr) "data" (p.dIx p.qEvalCptrMptr)
       (pv "proof_cptr")),
   frLoopPC [c' "Canonical Fr check before transcript absorption."] false p.numPointSets 1 0,
   .pre [.blank, c' "---- x4 ----",
         c' "x4 is the final PCS batching challenge, sampled after q_evals",
         c' "and before the opening proof point pi."]
     (namedSqPC p "X4_MPTR" 9 (1 + p.numPointSets))] ++
  g1ReadPC [.blank, c' "---- pi (1 uncompressed G1) ----",
            c' "pi is the KZG opening proof commitment. It is the last proof",
            c' "object absorbed into the transcript and later becomes one side of",
            c' "the final pairing check."] [] (pn "PI_MPTR" p.piMptr) none "data" 1
    (p.dIx p.piMptr) ++
  withPre [.blank] (closePC p.numInstanceCptr)

end Midfall.Ir
