import Midfall.Gen.Print
import Midfall.Gen.ToCst
import Midfall.Ir.Blocks.Transcript

/-!
# TranscriptSegment: the transcript segment, printed from its plan record

## Purpose
Part of the executable `midfall-text-test` (`NightfallText.lean`). It writes out the Nightfall
instance of the plan record `Midfall.Ir.TranscriptPlan` as data, each value with the deployed
line it was read from, and lists the comparisons of the segment `transcriptPC` (the whole range
899–1232) and of each of its builders (their own ranges) with the deployed file. It also runs the
segment, for the Nightfall record and for a small made-up record, in the vendored Yul
interpreter, to check that the erasure is Yul that runs (no unbound name, no arity error, no
shadowed declaration) and that every loop count and offset follows from the record.

## Main definitions
* `nightfallPlan`: the Nightfall record; `smallPlan`: 2 phases, 1 lookup with 0 helpers, no
  trashcan, 1 quotient limb.
* `planFacts`: the record's derived addresses against the deployed constants.
* `segmentComparisons`: the whole segment and nineteen builders, with their line ranges.
* `shadowS`, `shadowL`: a declaration that shadows a visible name (forbidden in Yul).
* `calldataOf`, `progOf`, `runOf`, `memFacts`, `runChecks`: the interpreter run and its checks.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The calldata of a run is built from the record: `PROOF_CPTR` zero bytes, then proof word `k`
(counted from `PROOF_CPTR`) holding `k + 1` (small, so every G1 coordinate and scalar is
canonical), then the instance count and the instances (`7` each). `keccak256` is the constant 0.

## References
SPEC §9 ("Text"); deployed `Halo2VerifierFee12345B8.sol` lines 57–184 (constants) and 899–1232
(the segment); template `TranscriptProofParser.yul`.
-/
set_option autoImplicit false

namespace Midfall.TextTest
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Gen

/-! ### The records -/

/-- **The Nightfall record**, read from the deployed file (line numbers in the comments). -/
def nightfallPlan : TranscriptPlan where
  numInstances := 19                        -- line 951 (`common_word(buf_len, 19)`), 954
  userPhases := [⟨15, 0, 0⟩]                 -- line 992 (one phase), 996 (0x0780 = 15 · 128);
                                            -- no challenge squeeze between 1004 and 1006
  lookupHelpers := [1, 1]                   -- lines 1051, 1067 ("1 helper(s)")
  numPermutationZs := 6                     -- line 1035 (0x0300 = 6 · 128)
  numTrashcans := 1                         -- line 1094 (0x80)
  numQuotients := 4                         -- line 1117 (0x0200)
  numEvals := 102                           -- line 1142 (0x0cc0 = 102 · 32)
  numPointSets := 5                         -- line 1197 (0xa0 = 5 · 32)
  truncatedChallenges := true               -- lines 1177–1186 (the mask)
  transcriptMptr := 0x80                    -- line 62
  vkDigestMptr := 0x2700                    -- line 72
  instanceCptr := 0x1ee4                    -- line 59
  numInstanceCptr := 0x1ec4                 -- line 58
  proofCptr := 0x64                         -- line 57
  challengeMptr := 0x69a0                   -- line 88
  thetaMptr := 0x69a0                       -- line 94
  commsMptrBase := 0x91e0                   -- line 178
  reversedEvalsMptr := 0x8520               -- line 157
  fComMptr := 0x6ae0                        -- line 106
  piMptr := 0x6b60                          -- line 107
  qEvalCptrMptr := 0x82c0                   -- line 142

/-- A small made-up record: 2 phases (the first with two challenges), 1 lookup with 0 helpers,
    1 permutation product, no trashcan, 1 quotient limb, no truncation. `NUM_INSTANCE_CPTR` is
    `PROOF_CPTR` plus the proof length the record implies. -/
def smallPlan : TranscriptPlan where
  numInstances := 2
  userPhases := [⟨2, 2, 0⟩, ⟨1, 0, 2⟩]
  lookupHelpers := [0]
  numPermutationZs := 1
  numTrashcans := 0
  numQuotients := 1
  numEvals := 3
  numPointSets := 2
  truncatedChallenges := false
  transcriptMptr := 0x80
  vkDigestMptr := 0x1000
  instanceCptr := 0x64 + 0x0520 + 0x20
  numInstanceCptr := 0x64 + 0x0520
  proofCptr := 0x64
  challengeMptr := 0x2000
  thetaMptr := 0x2040
  commsMptrBase := 0x3000
  reversedEvalsMptr := 0x2800
  fComMptr := 0x2200
  piMptr := 0x2280
  qEvalCptrMptr := 0x2300

/-- The small record's proof is `0x0520` bytes: 7 committed G1s (3 advice, 1 multiplicity,
    1 permutation product, 0 helpers, 1 accumulator, 1 quotient limb), 3 evaluations, `f_com`,
    2 `q_evals`, `pi`. -/
example : smallPlan.proofLen = 0x0520 := by decide

/-- The Nightfall record's derived quantities against the deployed constants: name, derived,
    deployed (line in the comment). -/
def planFacts : List (String × Nat × Nat) :=
  let p := nightfallPlan
  [("PROOF_CPTR + proof length = NUM_INSTANCE_CPTR", p.proofCptr + p.proofLen, 0x1ec4),  -- 58
   ("LOOKUP_M_COMMS_MPTR_BASE", p.lookupMBase, 0x9960),                -- line 179
   ("PERM_Z_COMMS_MPTR_BASE", p.permZBase, 0x9a60),                    -- line 180
   ("LOOKUP_HELPER_COMMS_MPTR_BASE", p.lookupHelperBase, 0x9d60),      -- line 181
   ("LOOKUP_Z_COMMS_MPTR_BASE", p.lookupZBase, 0x9e60),                -- line 182
   ("TRASHCAN_COMMS_MPTR_BASE", p.trashcanBase, 0x9f60),               -- line 183
   ("QUOTIENT_LIMB_COMMS_MPTR_BASE", p.quotientBase, 0x9fe0),          -- line 184
   ("BETA_MPTR", p.chAt 1, 0x69c0),                                    -- line 95
   ("X3_MPTR", p.chAt 8, 0x6aa0),                                      -- line 102
   ("X4_MPTR", p.chAt 9, 0x6ac0)]                                      -- line 103

/-! ### The comparisons -/

/-- Print a list of builders at indentation `ind`. -/
def pr (ind : Nat) (cs : List PCode) : String := printL ind (toCstL cs)

/-- **The comparisons of the segment**: the whole range, then each builder with its own range,
    printed with the Nightfall record's values (transcript words and slot indices are
    annotations, not printed). -/
def segmentComparisons : List (String × Nat × Nat × String) :=
  let p := nightfallPlan
  [("6 transcript segment", 899, 1232, pr 12 (transcriptPC p)),
   ("6a headPC", 899, 924, pr 12 (headPC p.vkDigestMptr p.transcriptMptr)),
   ("6b idAbsorbPC", 926, 944, pr 12 [idAbsorbPC 1]),
   ("6c instBlockPC", 946, 967, pr 12 [instBlockPC 19 0x1ee4 5]),
   ("6d proofCursorPC", 969, 991, pr 12 (proofCursorPC p.proofCptr p.commsMptrBase)),
   ("6e phasesPC", 992, 1004, pr 12 (phasesPC p 0 25 0 p.userPhases)),
   ("6f theta squeeze", 1011, 1011, pr 12 [namedSqPC p "THETA_MPTR" 0 85]),
   ("6g multiplicity loop", 1016, 1023, pr 12 [g1LoopPC [] "lookup_m_walk" (.ex "lkM") [] 2 1 0]),
   ("6h beta, gamma", 1029, 1030,
     pr 12 [namedSqPC p "BETA_MPTR" 1 9, namedSqPC p "GAMMA_MPTR" 2 1]),
   ("6i permutation loop", 1035, 1042, pr 12 [g1LoopPC [] "perm_z_walk" (.ex "permZ") [] 6 1 0]),
   ("6j lookupsPC", 1051, 1082, pr 12 (lookupsPC 0 25 0 0 p.lookupHelpers)),
   ("6k trashcan loop", 1094, 1101, pr 12 [g1LoopPC [] "trashcan_walk" (.ex "trash") [] 1 1 0]),
   ("6l y squeeze", 1106, 1106, pr 12 [namedSqPC p "Y_MPTR" 4 5]),
   ("6m quotient loop", 1117, 1124, pr 12 [g1LoopPC [] "quotient_walk" (.ex "quot") [] 4 1 0]),
   ("6n evaluation loop", 1142, 1157, pr 16 [frLoopPC
      [c' "Proof evaluation scalars must be canonical Fr elements",
       c' "before they are absorbed or made available to quotient",
       c' "reconstruction."] true 102 1 0]),
   ("6o f_com read", 1170, 1172,
     pr 12 (g1ReadPC [] [] (pn "F_COM_MPTR" 0x6ae0) none (.ex "fCom") 1 0)),
   ("6p x3 mask", 1177, 1186, pr 12 [x3MaskPC (p.chAt 8) (p.chIdx 8)]),
   ("6q q_eval loop", 1197, 1205,
     pr 12 [frLoopPC [c' "Canonical Fr check before transcript absorption."] false 5 1 0]),
   ("6r pi read", 1216, 1218, pr 12 (g1ReadPC [] [] (pn "PI_MPTR" 0x6b60) none (.ex "pi") 1 0)),
   ("6s closePC", 1220, 1232, pr 12 (closePC p.numInstanceCptr))]

/-! ### Shadowing -/

mutual
/-- The names visible after statement `s`, starting from the visible names `sc`; `none` if a
    declaration in `s` (or nested in it) redeclares a visible name, which Yul forbids. A
    function body sees only its parameters and results. `switch` is not produced by the
    builders and is reported as `none`. -/
def shadowS (sc : List String) : Stmt EVM.Op → Option (List String)
  | .letDecl xs _ => if xs.any (sc.contains ·) then none else some (xs ++ sc)
  | .block b => (shadowL sc b).map fun _ => sc
  | .cond _ b => (shadowL sc b).map fun _ => sc
  | .forLoop i _ q b => match shadowL sc i with
      | none => none
      | some s1 => match shadowL s1 q, shadowL s1 b with
        | some _, some _ => some sc
        | _, _ => none
  | .funDef _ ps rs b => (shadowL (ps ++ rs) b).map fun _ => sc
  | .switch _ _ _ => none
  | .assign _ _ | .exprStmt _ | .break | .continue | .leave => some sc
/-- The names visible after a statement list (see `shadowS`). -/
def shadowL (sc : List String) : List (Stmt EVM.Op) → Option (List String)
  | [] => some sc
  | s :: ss => match shadowS sc s with
    | none => none
    | some sc' => shadowL sc' ss
end

/-! ### The run -/

/-- The 32 big-endian bytes of `v`. -/
def wordBytes32 (v : Nat) : List UInt8 :=
  (List.range 32).map fun k => UInt8.ofNat (v / 256 ^ (31 - k) % 256)

/-- The calldata of a run (see Assumptions): `PROOF_CPTR` zero bytes, proof word `k` holding
    `k + 1`, the instance count, the instances. -/
def calldataOf (p : TranscriptPlan) : List UInt8 :=
  List.replicate p.proofCptr 0 ++
    ((List.range (p.proofLen / 32)).flatMap fun k => wordBytes32 (k + 1)) ++
    wordBytes32 p.numInstances ++ (List.range p.numInstances).flatMap fun _ => wordBytes32 7

/-- The program of a run: the four helpers the segment calls, `let r := FR_MODULUS`,
    `let success := 1`, then the segment's erasure. -/
def progOf (p : TranscriptPlan) : List (Stmt EVM.Op) :=
  toAstL ((transcriptInitPF 0x80).toCst ++ (commonWordPF 0).toCst ++ (g1PF 0).toCst ++
      (squeezePF p.transcriptMptr 0 .ch 0).toCst) ++
    [.letDecl ["r"] (some (.lit (.number frMod))),
     .letDecl ["success"] (some (.lit (.number 1)))] ++
    toAstL (toCstL (transcriptPC p))

/-- Run the program of `p` on the calldata of `q` (the same record unless testing a mismatch). -/
def runOf (p q : TranscriptPlan) : Result (Interp.SResult EVM.exec) :=
  Interp.run EVM.exec 1000000 (progOf p)
    { EvmState.init with env := { calldata := calldataOf q, keccakOf := fun _ => 0 } }

/-- The memory words the run must leave, computed from the record alone: address, expected
    word. The commitment regions mirror the proof words (proof word `k` holds `k + 1`), the
    evaluations are spilled, `Q_EVAL_CPTR_MPTR` holds the calldata offset of the `q_evals`. -/
def memFacts (p : TranscriptPlan) : List (Nat × Nat) :=
  let g := 4 * (p.totalAdvices + p.numLookups + p.numPermutationZs + p.totalHelpers +
    p.numLookups + p.numTrashcans + p.numQuotients)
  let gq := g - 4 * p.numQuotients
  let run (base first n : Nat) := (List.range n).map fun i => (base + 32 * i, first + i + 1)
  -- the accumulator of lookup `j` follows the helpers of lookups `≤ j` and the accumulators of
  -- lookups `< j`
  let accs := (List.range p.numLookups).flatMap fun j =>
    run (p.lookupZBase + 128 * j)
      (4 * (p.totalAdvices + p.numLookups + p.numPermutationZs +
        (p.lookupHelpers.take (j + 1)).sum + j)) 4
  run p.commsMptrBase 0 (4 * p.totalAdvices) ++
  run p.lookupMBase (4 * p.totalAdvices) (4 * p.numLookups) ++
  run p.permZBase (4 * (p.totalAdvices + p.numLookups)) (4 * p.numPermutationZs) ++
  accs ++
  run p.quotientBase gq (4 * p.numQuotients) ++
  run p.reversedEvalsMptr g p.numEvals ++
  run p.fComMptr (g + p.numEvals) 4 ++
  [(p.qEvalCptrMptr, p.proofCptr + 32 * (g + p.numEvals + 4))] ++
  run p.piMptr (g + p.numEvals + 4 + p.numPointSets) 4

/-- **The run checks** of record `p`: no shadowing; a normal end without halt; every memory fact;
    and, with `NUM_INSTANCE_CPTR` one word off, a halt (the final cursor check fails). One line
    each; `true` when all hold. -/
def runChecks (tag : String) (p : TranscriptPlan) : IO Bool := do
  let sh := (shadowL [] (progOf p)).isSome
  IO.println s!"{tag}: no shadowed declaration: {if sh then "OK" else "FAIL"}"
  let ok ← match runOf p p with
    | .ok (_, st, o) =>
        let normal := st.halted.isNone && o == .normal
        let bad := (memFacts p).filter fun (a, v) => loadWord st.memory a != BitVec.ofNat 256 v
        IO.println s!"{tag}: run ends normally: {if normal then "OK" else "FAIL"}; \
          {(memFacts p).length} memory words, {bad.length} differ"
        for (a, v) in bad.take 3 do
          IO.println s!"  word at {a}: expected {v}, got {(loadWord st.memory a).toNat}"
        pure (normal && bad.isEmpty)
    | .stuck => IO.println s!"{tag}: run is STUCK (ill-formed Yul)"; pure false
    | .outOfFuel => IO.println s!"{tag}: run is out of fuel"; pure false
  let off := { p with numInstanceCptr := p.numInstanceCptr + 32 }
  let neg ← match runOf off p with
    | .ok (_, st, _) => pure st.halted.isSome
    | _ => pure false
  IO.println s!"{tag}: NUM_INSTANCE_CPTR one word off halts: {if neg then "OK" else "FAIL"}"
  pure (sh && ok && neg)

end Midfall.TextTest
