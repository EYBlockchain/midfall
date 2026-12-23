import Midfall.Spec.Exclusions

/-!
# Midfall.Reference.ZeroSafe: the Rust verifier's verdict, without its panic on a zero denominator

## Purpose
The Rust verifier panics when an input `f` of a lookup has `f(x) + β = 0`, because it computes the
product of the other inputs of the chunk as `product * f.invert().unwrap()`
(`proofs/src/plonk/logup.rs:460`). The generated contract multiplies the other factors and does not
panic. Any prover can bring about such a zero (event A1, docs/contract-improvements.md), and a
statement that compares the contract with the Rust verifier must exclude those calls and is silent
about them. This file defines the verdict that has nothing to exclude there: **the Rust verifier
with that one line replaced by the products it stands for**, and everything else unchanged.
`Statements.SoundDespiteFailuresZeroSafe` is stated against it.

**Trusted: a reviewer must read this file.** The reading is short, because the file is written so
that the kernel checks most of it. The chain of functions from the verdict down to the line is
written here once, with the line as a parameter (`chunkPartials`). At Rust's line (`rustPartials`)
every function of the chain is *proved* equal to the Rust verifier's (`Midfall/Proofs/ZeroSafe/
Ties.lean`, up to `acceptsVia_rust : AcceptsVia rustPartials = Accepts`). So the chain is the port
with one hole, and what is left to read is the hole: `rustPartials` against `zeroSafePartials`.

    AcceptsVia ── verifyVia, repackVia ── readMsgsVia ── prepareVia
                                                            │
      prepareUpToAlgebra (Rust's, unchanged) ───────────────┤
      prepareFromAlgebraVia ────────────────────────────────┘
        └─ linearizeVia
             └─ partiallyEvaluateIdentitiesVia
                  └─ lookupExpressionsVia
                       └─ the hole: `chunkPartials`

Layer: Reference vocabulary. It imports `Midfall/Spec/Exclusions.lean` because the cut of `prepare`
after the evaluation reads (`prepareUpToAlgebra`, `prepare_split`) is there.

## Main definitions
* `ChunkPartials`: the type of the hole: from the values `f_j(x) + β` of one chunk to, for each `j`,
  the product of the others, or a failure.
* `rustPartials`: Rust's line, with its panic. `zeroSafePartials`: `∏_{k ≠ j} fs[k]`, never failing.
* `lookupExpressionsVia`, `partiallyEvaluateIdentitiesVia`, `linearizeVia`, `prepareFromAlgebraVia`,
  `prepareVia`, `prepareMsgsVia`, `verifyVia`, `readMsgsVia`, `repackVia`, `AcceptsVia`: the chain.
  Each is the text of the definition it is named after, with the calls to the chain replaced.
* `ZeroSafe.Accepts`: **the zero-safe verdict**, `AcceptsVia zeroSafePartials`.

## Main statements
None here. In `Midfall/Proofs/ZeroSafe/`: the ties to the Rust verifier (`Ties.lean`), and that the
two verdicts agree outside event A1 (`Bridges.lean`).

## Proof strategy
Not applicable.

## Assumptions
None. What the zero-safe verifier is not:
* It is not the Rust program: the Rust program rejects, by its panic, some proofs that this one may
  accept. They differ in that one line, and only on event A1.
* It is not claimed to be sound as a proof system. That is a matter of cryptography, as it is for
  the Rust verifier. What speaks for it: the identity of a chunk that the protocol states,
  `h(x) · ∏_j (f_j(x) + β) = ∑_j ∏_{k ≠ j} (f_k(x) + β)`, has no inverse in it, and this verifier
  checks it at the evaluation challenge, whether a factor is 0 there or not.

## References
Rust: `proofs/src/plonk/logup.rs:447-467` (the loop over the chunks), `plonk/mod.rs:488-608`,
`plonk/verifier.rs:475-651`. docs/contract-improvements.md A1; docs/SPEC.md §2.3, §2.5.
Ports: `Midfall/Reference/Exec/Logup.lean` (`expressions`), `Exec/Verifier.lean`,
`Midfall/Reference/Verdict.lean`, `Midfall/Reference/Accepts.lean`.
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

/-! ## 1. The hole -/

section Hole

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **How the partial products of one chunk of a lookup are computed.** The argument is the list of
    the chunk's denominators, `f_j(x) + β` for each input `f_j`. The result has at place `j` the
    product of all denominators but the `j`-th; or the computation fails. -/
abbrev ChunkPartials (p : ℕ) : Type := Array (Fr p) → Except Fault (Array (Fr p))

/-- **Rust's way** (`logup.rs:458-461`): the product of all denominators, times the inverse of the
    `j`-th. On a denominator 0 the inverse does not exist and `unwrap` panics. Word for word the
    lines of the port, `Logup.expressions`. -/
def rustPartials : ChunkPartials p := fun withBeta =>
  let product := withBeta.foldl (init := 1) (fun a b => a * b)
  mapExceptArray (fun f => match invert f with
        | none => .error (Fault.panic "proofs/src/plonk/logup.rs:460")
        | some fi => .ok (product * fi)) withBeta

/-- **The zero-safe way**: at place `j` the product `∏_{k ≠ j} fs[k]`, by multiplication only. It
    never fails. When no denominator is 0 it is what Rust computes (`rustPartials_cases`,
    `Midfall/Proofs/ZeroSafe/Bridges.lean`). The generated contract computes the same products from
    those of the factors before and after each place (`quotient.rs:1655-1703`). -/
def zeroSafePartials : ChunkPartials p := fun fs =>
  .ok (Array.ofFn fun j : Fin fs.size => ∏ k ∈ Finset.univ.erase j, fs[k])

end Hole

/-! ## 2. The chain, up to the queries of the opening -/

section Identities

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **The identities of one lookup** (`logup.rs:382-482`): the text of `Logup.expressions`, where
    the computation of the partial products is the parameter `chunkPartials`. At `rustPartials` it
    is `Logup.expressions` (`lookupExpressionsVia_rust`). The line numbers and the reasons for each
    step are in the port. -/
def lookupExpressionsVia (chunkPartials : ChunkPartials p)
    (ev : Logup.Evals (Fr p)) (l0 lLast lBlind theta beta : Fr p)
    (argument : LogupChunkedArgument (Fr p))
    (adviceEvals fixedEvals instanceEvals challenges : Array (Fr p)) :
    Except Fault (Array (Fr p)) := do
  let activeRows := 1 - (lLast + lBlind)
  let cb := Logup.evalCallbacks adviceEvals fixedEvals instanceEvals challenges
  let evaluateExpressions (exprs : Array (Expression (Fr p))) :
      Except Fault (Array (Fr p)) :=
    mapExceptArray (fun e => Expression.evaluate cb e) exprs
  let compressExpressions (exprs : Array (Expression (Fr p))) :
      Except Fault (Fr p) := do
    let vs ← evaluateExpressions exprs
    return vs.foldl (init := 0) fun acc v => acc * theta + v
  let compressedTable ← compressExpressions argument.tableExpressions
  let sel ← Logup.swapRemove0 (← evaluateExpressions #[argument.selector])
  let boundary := (l0 + lLast) * ev.accumulatorEval
  let pairs := List.zip argument.inputExpressionChunks.toList ev.helperEvals.toList
  let mut sumHelpers : Fr p := 0
  let mut helperConstraints : Array (Fr p) := #[]
  for (chunk, helperEval) in pairs do
    let withBeta ← mapExceptArray
      (fun input => do pure ((← compressExpressions input) + beta)) chunk
    let product := withBeta.foldl (init := 1) (fun a b => a * b)
    -- the hole
    let partials ← chunkPartials withBeta
    let sum := partials.foldl (init := 0) (fun a b => a + b)
    sumHelpers := sumHelpers + helperEval
    helperConstraints := helperConstraints.push (helperEval * product - sum)
  let diff := ((ev.accumulatorNextEval - ev.accumulatorEval - sel * sumHelpers)
                * (compressedTable + beta)) + ev.multiplicitiesEval
  let accumulatorConstraint := diff * activeRows
  return #[boundary] ++ helperConstraints ++ #[accumulatorConstraint]

/-- **All identities at `x`** (`plonk/mod.rs:488-608`): the text of `partiallyEvaluateIdentities`,
    with `lookupExpressionsVia chunkPartials` for the lookups. At `rustPartials` it is
    `partiallyEvaluateIdentities` (`partiallyEvaluateIdentitiesVia_rust`). -/
def partiallyEvaluateIdentitiesVia (chunkPartials : ChunkPartials p) {G₁ : Type}
    (delta : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (fixedEvals : Array (Fr p))
    (instanceEvals : Array (Array (Fr p)))
    (adviceEvals : Array (Array (Fr p)))
    (permutationEvals : Array (Array (Permutation.SetEvaluated (Fr p))))
    (lookupEvals : Array (Array (Logup.Evals (Fr p))))
    (trashcanEvals : Array (Array (Trash.Eval (Fr p))))
    (permutationsCommon : Permutation.CommonEvaluated (Fr p))
    (x xn beta gamma theta trashChallenge : Fr p) (challenges : Array (Fr p)) :
    Except Fault (Array (Option Nat × Fr p)) := do
  let tri ← lagrangeTriple vk x xn
  let lLast := tri.lLast
  let lBlind := tri.lBlind
  let l0 := tri.l0
  let oneProof (ae ie : Array (Fr p))
      (pe : Array (Permutation.SetEvaluated (Fr p)))
      (le : Array (Logup.Evals (Fr p))) (te : Array (Trash.Eval (Fr p))) :
      Except Fault (Array (Option Nat × Fr p)) := do
    let cb := Expression.verifierCallbacks (F := Fr p) ae fixedEvals ie challenges;
    let gateTerms ← vk.cs.gates.toList.foldlM (init := #[]) fun acc g => do
      let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
      let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
      let simples := sels.map (fun s => s.index)
      let selIdx := match simples with | x :: _ => some x | [] => none
      pure (acc ++ (es.map fun e => (selIdx, e)))
    let permEs ← Permutation.expressions (p := p) vk.cs vk.csDegree pe
      permutationsCommon ae fixedEvals ie l0 lLast lBlind beta gamma x delta
    let chunked ← mapExceptArray
      (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
    let lookupTerms ← (List.zip le.toList chunked.toList).foldlM (init := #[])
      fun acc pair => do
        let es ← lookupExpressionsVia chunkPartials pair.1 l0 lLast lBlind theta beta
          pair.2 ae fixedEvals ie challenges
        pure (acc ++ (es.map fun e => (none, e)))
    let trashTerms ← (List.zip te.toList vk.cs.trashcans.toList).foldlM
      (init := #[]) fun acc pair => do
        let es ← Trash.expressions (p := p) pair.1 pair.2 trashChallenge
          ae fixedEvals ie challenges
        pure (acc ++ (es.map fun e => (none, e)))
    pure (gateTerms ++ (permEs.map fun e => (none, e)) ++ lookupTerms ++ trashTerms)
  let zipped := List.zip
    (List.zip (List.zip (List.zip adviceEvals.toList instanceEvals.toList)
                permutationEvals.toList) lookupEvals.toList) trashcanEvals.toList
  let rows ← (zipped.foldlM (init := (#[ ] : Array (Option Nat × Fr p)))
    fun acc e => do
      let row ← oneProof e.1.1.1.1 e.1.1.1.2 e.1.1.2 e.1.2 e.2
      pure (acc ++ row))
  pure rows

/-- **From the evaluations to the opening queries** (`plonk/verifier.rs:475-647`): the text of
    `Verifier.linearize`, with `partiallyEvaluateIdentitiesVia chunkPartials`. At `rustPartials` it
    is `Verifier.linearize` (`linearizeVia_rust`). -/
def linearizeVia (chunkPartials : ChunkPartials p) {G₁ : Type}
    (delta : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (adviceCommitments : Array (Array G₁))
    (committedInstances : Array (Array G₁))
    (y beta gamma theta trashChallenge : Fr p) (challenges : Array (Fr p))
    (alg : Verifier.AlgebraRead (Fr p) G₁) :
    Except Fault (Array (VerifierQuery (Fr p) G₁)) := do
  let expressions ← (partiallyEvaluateIdentitiesVia chunkPartials (delta := delta)
    (vk := vk) (fixedEvals := alg.fixedEvals) (instanceEvals := alg.instanceEvals)
    (adviceEvals := alg.adviceEvals)
    (permutationEvals := alg.permutationsEvaluated.map (fun e => e.sets))
    (lookupEvals := alg.lookupsEvaluated.map (fun row => row.map (fun e => e.evaluated)))
    (trashcanEvals := alg.trashcansEvaluated.map (fun row => row.map (fun e => e.evaluated)))
    (permutationsCommon := alg.permutationsCommon) (x := alg.x) (xn := alg.xn) (beta := beta)
    (gamma := gamma) (theta := theta) (trashChallenge := trashChallenge)
    (challenges := challenges))
  let linCom ← (computeLinearizationCommitment (F := Fr p) (G₁ := G₁)
    expressions vk alg.x y alg.xn alg.splittingFactor alg.quotientLimbComs)
  let queries ← (Verifier.collectQueries (p := p) alg.nbCommitted vk alg.x
    (committedInstances := committedInstances) (adviceCommitments := adviceCommitments)
    (instanceEvals := alg.instanceEvals) (adviceEvals := alg.adviceEvals)
    (permutationsEvaluated := alg.permutationsEvaluated)
    (lookupsEvaluated := alg.lookupsEvaluated) (trashcansEvaluated := alg.trashcansEvaluated)
    (fixedEvals := alg.fixedEvals) (permutationsCommon := alg.permutationsCommon)
    (linCom := linCom))
  pure queries

end Identities

/-! ## 3. The chain, up to the verdict -/

section Verdict

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The second half of `prepare`** (`plonk/verifier.rs:475-651`): the text of
    `prepareFromAlgebra`, with `linearizeVia chunkPartials`. At `rustPartials` it is
    `prepareFromAlgebra` (`prepareFromAlgebraVia_rust`). -/
def prepareFromAlgebraVia (chunkPartials : ChunkPartials p) (delta : Fr p) (feat : Features)
    (pcs : Pcs p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (committedInstances : Array (Array G₁)) (instances : Array (Array (Array (Fr p))))
    (trace : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) :
    TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  let committed := if feat.committedInstances then committedInstances
                   else arrayReplicate instances.size (#[] : Array G₁)
  let queries ← StateT.lift (linearizeVia chunkPartials (delta := delta) vk
    (adviceCommitments := trace.adviceCommitments) (committedInstances := committed)
    (y := trace.y) (beta := trace.beta) (gamma := trace.gamma) (theta := trace.theta)
    (trashChallenge := trace.trashChallenge) (challenges := trace.challenges) alg)
  let t ← StateT.get
  match (pcs.multiPrepare queries).run t with
  | .ok (guard, t2) =>
      StateT.set t2
      pure guard
  | .error (Fault.panic site) => throw (Fault.panic site)
  | .error (Fault.error _) => throw (Fault.error Error.opening)

/-- **`prepare` in the shape of the generated contract**: one proof, one committed instance (the
    identity), one column `inst` of public inputs. It is the first half, which is Rust's own
    (`prepareUpToAlgebra`), followed by `prepareFromAlgebraVia chunkPartials`. That Rust's `prepare`
    is its two halves is `prepare_split`; so at `rustPartials` this is Rust's `prepare` on those
    arguments (`prepareVia_rust`). -/
def prepareVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) :
    TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  let (trace, alg) ← prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst)
  prepareFromAlgebraVia chunkPartials E.delta F
    (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk solCommitted
    (solInstances inst) trace alg

/-- **The run on a list of messages**: the text of `prepareMsgs`, with `prepareVia`. The messages
    are written as the bytes of a native proof (`msgsWire`, which names the fold in `prepareMsgs`)
    and the run reads those. The event A3 is stated with it. At `rustPartials` it is `prepareMsgs`
    (`prepareMsgsVia_rust`). -/
def prepareMsgsVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) : Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  let (g, t) ← (prepareVia (Gₜ := Gₜ) chunkPartials E F vk inst).run
    (Transcript.initWithHash H (msgsWire E ms))
  t.assertEmpty
  pure g

/-- **The verifier on native proof bytes**: the text of `Reference.verify`, with `prepareVia`. At
    `rustPartials` it is `Reference.verify` (`verifyVia_rust`). -/
def verifyVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit := do
  let (g, t) ← (prepareVia (Gₜ := Gₜ) chunkPartials E F vk inst).run
    (Transcript.initWithHash H π)
  t.assertEmpty
  unless DualMSM.check g params do throw (Fault.error Error.opening)

/-- **The messages that the verifier reads** from the native proof `π`: the text of
    `Reference.readMsgs`, with `prepareVia`. `none` if the run fails or does not end at the end of
    `π`. At `rustPartials` it is `Reference.readMsgs` (`readMsgsVia_rust`).

    The messages do not depend on `chunkPartials`: only whether the run reaches the end does. -/
def readMsgsVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    Option (List (Msg (Fr p) G₁)) := do
  let (_, t) ← ((prepareVia (Gₜ := Gₜ) chunkPartials E F vk inst).run
    (Transcript.initWithHash H π)).toOption
  if t.buffer.size ≠ t.pos then none
  else
    let wG1 := (hashableG1 E.g1).width
    let wFr := (hashableFr (p := p)).width
    t.log.toList.mapM fun rec =>
      if rec.1 == wG1 then (E.g1.ofCompressed? rec.2).map Msg.g1
      else if rec.1 == wFr then (frOfRepr? (p := p) rec.2).map Msg.fr
      else none

/-- **The calldata the contract expects** for `π` and `inst`: the text of `Reference.repack`, with
    `readMsgsVia`. At `rustPartials` it is `Reference.repack` (`repackVia_rust`). -/
def repackVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    Option Bytes :=
  (readMsgsVia (Gₜ := Gₜ) chunkPartials E H F vk inst π).map fun ms =>
    calldataOf E.g1 ms (inst.toList.map frWord)

/-- **The verdict on a calldata**: the text of `Reference.Accepts`, with `verifyVia` and
    `repackVia`. There are a native proof `π` and exactly `ni` public inputs `inst` such that the
    verifier accepts them, `cd` is their calldata, and the accumulator in `inst` passes Rust's
    check. At `rustPartials` it is `Reference.Accepts` (`acceptsVia_rust`). -/
def AcceptsVia (chunkPartials : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)),
    inst.size = ni ∧
    verifyVia (Gₜ := Gₜ) chunkPartials E H F params vk inst π = .ok () ∧
    repackVia (Gₜ := Gₜ) chunkPartials E H F vk inst π = some cd ∧
    accumulatorOk E params vk acc inst

/-- **The zero-safe verdict: the Rust verifier, with the partial products of a lookup multiplied
    out, accepts the call whose calldata is `cd`.**

    In words: some native proof with `ni` public inputs has the calldata `cd`; its accumulator, if
    the contract is configured with one, passes Rust's check; and the verifier accepts it that does
    all that the Rust verifier does, except that where Rust writes `product * f.invert().unwrap()`
    (`logup.rs:460`) it takes the product of the other factors.

    How it relates to `Reference.Accepts`, both proved in `Midfall/Proofs/ZeroSafe/Bridges.lean`:
    what the Rust verifier accepts, this one accepts (`zeroSafe_accepts_of_accepts`); what this one
    accepts, the Rust verifier accepts, unless it panics on a zero denominator
    (`accepts_or_a1_of_zeroSafe`).

    What it does not say: that a proof accepted here proves something; see the module docstring. -/
def ZeroSafe.Accepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  AcceptsVia zeroSafePartials E H F params vk ni acc cd

end Verdict

/-! ## 4. Known-answer checks of the hole

Over the field of 17 elements. With no zero the two ways agree; with one zero only its own place is
not 0, and Rust panics; with two zeros every place is 0. -/

section Kats

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The value of a computation of partial products, as numbers; `none` for a failure. -/
private def partialsKat (r : Except Fault (Array (Fr 17))) : Option (List Nat) :=
  match r with
  | .ok a => some (a.toList.map ZMod.val)
  | .error _ => none

#guard partialsKat (zeroSafePartials #[2, 3, 5]) == some [15, 10, 6]
#guard partialsKat (rustPartials #[2, 3, 5]) == some [15, 10, 6]
#guard partialsKat (zeroSafePartials #[2, 0, 5]) == some [0, 10, 0]
#guard partialsKat (rustPartials #[2, 0, 5]) == none
#guard partialsKat (zeroSafePartials #[0, 3, 0]) == some [0, 0, 0]
#guard partialsKat (zeroSafePartials #[0]) == some [1]
#guard partialsKat (zeroSafePartials #[]) == some []

end Kats

end Midfall.Reference
