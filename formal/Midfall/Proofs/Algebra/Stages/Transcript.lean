import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Algebra.Stages.Chain

/-!
# Midfall.Proofs.Algebra.Stages.Transcript: the transcript, as a typed stage

## Purpose
Stage 2 of the chain (`StageFns.transcript`). The transcript section of the contract
(`Midfall.Ir.transcriptPC`, template `TranscriptProofParser.yul`) absorbs the key's digest, the
public inputs and the proof into a Keccak sponge and squeezes every challenge. Here the same
computation is a total function on field elements and points, `transcriptT`, driven by the counts of
the plan. Group W2 of docs/STAGES.md compares the code with it, and group V1 compares it with the
Reference. Layer: algebra (SPEC §10), parts 1 and 2.

## Main definitions
* `Sponge`, `SpongeM`: the state of the walk (the bytes absorbed since the last squeeze, and the
  messages not yet read), and a computation on it that can fail.
* `absorbT`, `squeezeT`, `pointT`, `scalarT`, `timesT`: the steps. A squeeze replaces the absorbed
  bytes by the digest, as Rust's transcript does (`Reference/Exec/Transcript.lean`).
* `headT`, `phasesT`, `lookupsT`, `traceT`, `algebraT`, `bodyT`, `firstT`, `openT`: the parts of
  the walk. `FirstReads`, `OpenReads`: what the two halves read.
* `transcriptT`: **the typed transcript**.
* `Reads.evalNamed`, `Reads.ptNamed`, `Reads.userNamed`: a value of the proof by its name in the
  plan.
* `traceOf`, `algebraOf`: the records of the Reference's first half, made from the typed reads.
* `SameSponge`: the Reference's transcript and the typed sponge are in the same state.
* `FirstHalf`: **what the typed reads have in common with the Reference's first half**.

## Main statements
None (definitions only). The rules for the comparison with the Reference are in
`TranscriptStep.lean`, the relations with the machine's state in `TranscriptRel.lean`.

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The two comparisons: `transcript_refines` (`Stages/Transcript/Section.lean`) and `mirror`
(`Stages/TranscriptV.lean`). The definitions are also tested against the Reference and a recorded
proof: test/corpus/TranscriptStage.lean.

## References
Rust: `proofs/src/plonk/verifier.rs:70-439` (first half), `proofs/src/poly/kzg/mod.rs:363-534`
(opening), `proofs/src/transcript/implementors.rs:195-212` (the sponge). Template
`templates/partials/verifier/TranscriptProofParser.yul`. docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-! ### The sponge -/

/-- **The state of the walk.** -/
structure Sponge (F G : Type) where
  /-- The bytes absorbed since the last squeeze, the digest of that squeeze first. This is what the
      transcript buffer of the contract holds, and `Transcript.state` of the Reference. -/
  state : Bytes
  /-- The messages not yet read. -/
  rest : List (Msg F G)

/-- A computation on the sponge. `none`: the next message is not of the kind that is read. -/
abbrev SpongeM (F G : Type) := StateT (Sponge F G) Option

section Steps
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

/-- Absorb bytes that are not part of the proof. -/
def absorbT (b : Bytes) : SpongeM (Fr q) G Unit := fun s =>
  some ((), { s with state := s.state ++ b })

/-- **Squeeze a challenge**: the hash of the absorbed bytes, reduced modulo the field's order. The
    digest itself, not the challenge, replaces the absorbed bytes. -/
def squeezeT (H : Halo2.Hash) : SpongeM (Fr q) G (Fr q) := fun s =>
  some (frOfDigest (H s.state), { s with state := wordToBytesBE (H s.state) })

/-- Read one point and absorb its 128-byte form. -/
def pointT (g1 : G1Codec G) : SpongeM (Fr q) G G := fun s =>
  match s.rest with
  | .g1 P :: ms => some (P, ⟨s.state ++ g1.toEip P, ms⟩)
  | _ => none

/-- Read one scalar and absorb its 32 bytes, the most significant first. -/
def scalarT : SpongeM (Fr q) G (Fr q) := fun s =>
  match s.rest with
  | .fr a :: ms => some (a, ⟨s.state ++ frToInputBE a, ms⟩)
  | _ => none

/-- Do a step `n` times, and keep the results in order. -/
def timesT {F A : Type} (m : SpongeM F G A) : Nat → SpongeM F G (List A)
  | 0 => pure []
  | n + 1 => do return (← m) :: (← timesT m n)

end Steps

/-! ### The walk -/

/-- What the first half of the walk reads: everything up to the last evaluation. -/
structure FirstReads (F G : Type) where
  /-- The commitments and the quotient's limbs, in reading order. -/
  pts : List G
  /-- The challenges of the user phases, in the order squeezed. -/
  user : List F
  /-- Lookup challenge. -/
  theta : F
  /-- Permutation and lookup challenge. -/
  beta : F
  /-- Permutation challenge. -/
  gamma : F
  /-- Trash challenge. -/
  trash : F
  /-- The challenge that folds the identities. -/
  y : F
  /-- The evaluation challenge. -/
  x : F
  /-- The evaluations, in reading order. -/
  evals : List F

/-- What the opening argument reads. -/
structure OpenReads (F G : Type) where
  /-- Batches the polynomials of a point set. -/
  x1 : F
  /-- Batches the point sets. -/
  x2 : F
  /-- The commitment to `f`. -/
  fCom : G
  /-- The second evaluation challenge, cut if challenges are truncated. -/
  x3 : F
  /-- One evaluation at `x3` for each point set. -/
  qEvals : List F
  /-- Batches the final evaluations and commitments. -/
  x4 : F
  /-- The proof of the last opening. -/
  pi : G

/-- The two halves together. -/
def Reads.ofParts {F G : Type} (a : FirstReads F G) (b : OpenReads F G) : Reads F G where
  pts := a.pts ++ [b.fCom, b.pi]
  evals := a.evals
  qEvals := b.qEvals
  user := a.user
  theta := a.theta
  beta := a.beta
  gamma := a.gamma
  trash := a.trash
  y := a.y
  x := a.x
  x1 := b.x1
  x2 := b.x2
  x3 := b.x3
  x4 := b.x4

section Walk
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

/-- **The public data**: the key's digest, the committed instance (the identity point), the number
    of public inputs as a field element, the public inputs. -/
def headT [One G] (g1 : G1Codec G) (digest : Fr q) (inst : Array (Fr q)) :
    SpongeM (Fr q) G Unit := do
  absorbT (frToInputBE digest)
  absorbT (g1.toEip 1)
  absorbT (frToInputBE (inst.size : Fr q))
  inst.toList.forM fun v => absorbT (frToInputBE v)

/-- **The user phases**: for each, its advice commitments, then its challenges. The pairs are the
    numbers of commitments and of challenges of the phases. -/
def phasesT (g1 : G1Codec G) (H : Halo2.Hash) :
    List (Nat × Nat) → SpongeM (Fr q) G (List G × List (Fr q))
  | [] => pure ([], [])
  | (a, c) :: ps => do
      let adv ← timesT (pointT g1) a
      let ch ← timesT (squeezeT H) c
      let r ← phasesT g1 H ps
      return (adv ++ r.1, ch ++ r.2)

/-- **The lookups' helpers and running sums**: for each lookup, with its number of helpers, the
    helpers and then the running sum. -/
def lookupsT (g1 : G1Codec G) : List Nat → SpongeM (Fr q) G (List G)
  | [] => pure []
  | n :: ns => do
      let hs ← timesT (pointT g1) n
      let z ← pointT g1
      return hs ++ z :: (← lookupsT g1 ns)

/-- **The walk up to `y`**: what Rust's `parse_trace` reads (`plonk/verifier.rs:105-215`), after the
    public data. In the result no evaluation is there yet, `x` is 0, and the limbs are missing. -/
def traceT (g1 : G1Codec G) (H : Halo2.Hash) (P : ProtocolPlan) :
    SpongeM (Fr q) G (FirstReads (Fr q) G) := do
  let ph ← phasesT g1 H ((P.advicePhases.map List.length).zip (P.challengePhases.map List.length))
  let theta ← squeezeT H
  let ms ← timesT (pointT g1) P.helpers.length
  let beta ← squeezeT H
  let gamma ← squeezeT H
  let zs ← timesT (pointT g1) P.permSets
  let lk ← lookupsT g1 P.helpers
  let trash ← squeezeT H
  let ts ← timesT (pointT g1) P.trash
  let y ← squeezeT H
  return { pts := ph.1 ++ ms ++ zs ++ lk ++ ts, user := ph.2, theta, beta, gamma, trash, y,
           x := 0, evals := [] }

/-- **The walk from the quotient's limbs to the last evaluation**: what Rust's
    `verify_algebraic_constraints` reads (`plonk/verifier.rs:283-439`). `t` is what was read before;
    the limbs, `x` and the evaluations are added to it. -/
def algebraT (g1 : G1Codec G) (H : Halo2.Hash) (P : ProtocolPlan) (t : FirstReads (Fr q) G) :
    SpongeM (Fr q) G (FirstReads (Fr q) G) := do
  let limbs ← timesT (pointT g1) P.limbs
  let x ← squeezeT H
  let evals ← timesT scalarT P.evals.length
  return { t with pts := t.pts ++ limbs, x, evals }

/-- **The first half of the walk after the public data**: the user phases to the last evaluation. -/
def bodyT (g1 : G1Codec G) (H : Halo2.Hash) (P : ProtocolPlan) :
    SpongeM (Fr q) G (FirstReads (Fr q) G) := do algebraT g1 H P (← traceT g1 H P)

/-- **The first half of the walk**: from the key's digest to the last evaluation
    (`plonk/verifier.rs:70-439`). -/
def firstT [One G] (g1 : G1Codec G) (H : Halo2.Hash) (P : ProtocolPlan) (digest : Fr q)
    (inst : Array (Fr q)) : SpongeM (Fr q) G (FirstReads (Fr q) G) := do
  headT g1 digest inst
  bodyT g1 H P

/-- **The cut of `x3`**: with truncated challenges, the lowest 128 bits. This is Rust's `truncate`
    for the 255 bits of the scalar field (`utils/arithmetic.rs:247-252`), and the contract's mask
    (`TranscriptProofParser.yul:366`). -/
def cutX3 (trunc : Bool) (a : Fr q) : Fr q := if trunc then ((a.val % 2 ^ 128 : ℕ) : Fr q) else a

/-- **The second half of the walk**: the opening argument for `n` point sets
    (`poly/kzg/mod.rs:363-534`). -/
def openT (g1 : G1Codec G) (H : Halo2.Hash) (trunc : Bool) (n : Nat) :
    SpongeM (Fr q) G (OpenReads (Fr q) G) := do
  let x1 ← squeezeT H
  let x2 ← squeezeT H
  let fCom ← pointT g1
  let x3 ← squeezeT H
  let qEvals ← timesT scalarT n
  let x4 ← squeezeT H
  let pi ← pointT g1
  return { x1, x2, fCom, x3 := cutX3 trunc x3, qEvals, x4, pi }

/-- **The typed transcript** (stage 2): walk the messages with the counts of the plan.

    `digest` is the key's `transcriptRepr`, `inst` the public inputs, `ms` the messages of the
    proof. The result is `none` exactly when the kinds of the messages are not those of this walk,
    a message too many included. -/
def transcriptT [One G] (g1 : G1Codec G) (H : Halo2.Hash) (p : Midfall.Gen.Plan) (digest : Fr q)
    (inst : Array (Fr q)) (ms : List (Msg (Fr q) G)) : Option (Reads (Fr q) G) := do
  let (a, s) ← (firstT g1 H p.protocol digest inst).run ⟨Bytes.empty, ms⟩
  let (b, s) ← (openT g1 H p.input.render.truncatedChallenges p.sets.length).run s
  if s.rest.isEmpty then some (.ofParts a b) else none

end Walk

/-! ### A value of the proof by its name -/

namespace Reads
variable {F G : Type} (rd : Reads F G) (P : ProtocolPlan)

/-- The evaluation of the polynomial `s` at the rotation `rot`: the one at the position that the
    plan gives it (`ProtocolPlan.evalIndex`). 0 if the proof has none. -/
def evalNamed [Zero F] (s : CommitSlot) (rot : Int) : F := rd.evals.getD (P.evals.idxOf (s, rot)) 0

/-- The point with the name `c`, by its position in `ProtocolPlan.points`. The identity if the proof
    has none. -/
def ptNamed [One G] (c : ProofPoint) : G := rd.pts.getD (P.points.idxOf c) 1

/-- The user challenge number `j` of the key. They are squeezed phase by phase
    (`ProtocolPlan.challengePhases`). 0 if no phase has it. -/
def userNamed [Zero F] (j : Nat) : F := rd.user.getD (P.challengePhases.flatten.idxOf j) 0

/-- The part of the reads that the opening argument reads. -/
def opening [One G] : OpenReads F G :=
  { x1 := rd.x1, x2 := rd.x2, fCom := rd.ptNamed P .fCom, x3 := rd.x3, qEvals := rd.qEvals,
    x4 := rd.x4, pi := rd.ptNamed P .pi }

end Reads

/-! ### The Reference's records, made from the reads -/

section Records
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type} [One G]

/-- The commitments of lookup `l`, which has `n` helpers. -/
def lookupComsOf (P : ProtocolPlan) (rd : Reads (Fr q) G) (l n : Nat) : Logup.Committed G :=
  { multiplicities := rd.ptNamed P (.com (.lookupM 0 l))
    helperPolys := ((List.range n).map fun j => rd.ptNamed P (.com (.lookupHelper 0 l j))).toArray
    accumulator := rd.ptNamed P (.com (.lookupAcc 0 l)) }

/-- The evaluations of lookup `l`, which has `n` helpers. -/
def lookupEvalsOf (P : ProtocolPlan) (rd : Reads (Fr q) G) (l n : Nat) : Logup.Evals (Fr q) :=
  { multiplicitiesEval := rd.evalNamed P (.lookupM 0 l) 0
    helperEvals := ((List.range n).map fun j => rd.evalNamed P (.lookupHelper 0 l j) 0).toArray
    accumulatorEval := rd.evalNamed P (.lookupAcc 0 l) 0
    accumulatorNextEval := rd.evalNamed P (.lookupAcc 0 l) 1 }

/-- The commitments of the permutation products. -/
def permComsOf (P : ProtocolPlan) (rd : Reads (Fr q) G) : Permutation.Committed G :=
  ⟨((List.range P.permSets).map fun i => rd.ptNamed P (.com (.permProduct 0 i))).toArray⟩

/-- The evaluations of permutation product `i`: at the row, at the next row and, except for the last
    product, at the last usable row. -/
def permEvalsOf (P : ProtocolPlan) (rd : Reads (Fr q) G) (i : Nat) :
    Permutation.SetEvaluated (Fr q) :=
  { permutationProductEval := rd.evalNamed P (.permProduct 0 i) 0
    permutationProductNextEval := rd.evalNamed P (.permProduct 0 i) 1
    permutationProductLastEval := if i + 1 < P.permSets then
      some (rd.evalNamed P (.permProduct 0 i) (-(P.rotationLast : Int))) else none }

/-- **The Reference's trace, made from the reads**: each commitment by its name in the plan, each
    challenge the one of the reads. One proof, so each list of the trace has one entry. -/
def traceOf (P : ProtocolPlan) (vk : VerifyingKey (Fr q) G) (rd : Reads (Fr q) G) :
    VerifierTrace (Fr q) G :=
  { adviceCommitments := #[((List.range vk.cs.numAdviceColumns).map fun c =>
      rd.ptNamed P (.com (.advice 0 c))).toArray]
    lookups := #[(P.helpers.mapIdx (lookupComsOf P rd)).toArray]
    trashcans := #[((List.range P.trash).map fun i =>
      ⟨rd.ptNamed P (.com (.trash 0 i))⟩).toArray]
    permutations := #[permComsOf P rd]
    challenges := ((List.range vk.cs.numChallenges).map (rd.userNamed P)).toArray
    beta := rd.beta
    gamma := rd.gamma
    theta := rd.theta
    trashChallenge := rd.trash
    y := rd.y }

/-- The Lagrange values `l_0(x), …, l_(n-1)(x)`, as the Reference computes them for `n` public
    inputs (`plonk/verifier.rs:345-349`; all instance queries are at rotation 0). -/
def instLagrange (vk : VerifyingKey (Fr q) G) (x : Fr q) (n : Nat) : Array (Fr q) :=
  vk.domain.lIRange x (x ^ vk.n) ((List.range n).map fun i => (i : Int))

/-- The evaluation at `x` of the polynomial of the public inputs, as the Reference computes it
    (`plonk/verifier.rs:366-374`). The Lagrange stage of the contract computes the same value
    (`Lagr.instEval`), unless `x` is in the domain. -/
def publicEvalOf (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q)) (x : Fr q) : Fr q :=
  (List.zip inst.toList (instLagrange vk x inst.size).toList).foldl (fun a e => a + e.1 * e.2) 0

/-- **The Reference's `AlgebraRead`, made from the reads**: each evaluation by its name in the plan.

    The two entries that are no evaluation of the proof: a public instance column's
    (`publicEvalOf`), and a simple selector's, which the Reference fills with 1
    (`plonk/verifier.rs:404-411`). -/
def algebraOf (P : ProtocolPlan) (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q))
    (rd : Reads (Fr q) G) : Verifier.AlgebraRead (Fr q) G :=
  { nbCommitted := 1
    quotientLimbComs := ((List.range P.limbs).map fun i => rd.ptNamed P (.limb i)).toArray
    x := rd.x
    splittingFactor := rd.x ^ (vk.n - 1)
    xn := rd.x ^ vk.n
    minRot := 0
    maxRot := 0
    maxInstanceLen := inst.size
    rotations := (List.range inst.size).map fun i => (i : Int)
    lIS := instLagrange vk rd.x inst.size
    instanceEvals := #[(vk.cs.instanceQueries.toList.map fun e =>
      if e.1.index < 1 then rd.evalNamed P (.instance_ 0 e.1.index) e.2.int
      else publicEvalOf vk inst rd.x).toArray]
    adviceEvals := #[(vk.cs.adviceQueries.toList.map fun e =>
      rd.evalNamed P (.advice 0 e.1.index) e.2.int).toArray]
    fixedEvals := (vk.cs.fixedQueries.toList.map fun e =>
      if vk.cs.hasSimpleSelectorCol e.1.index then 1
      else rd.evalNamed P (.fixed e.1.index) e.2.int).toArray
    permutationsCommon :=
      ⟨((List.range P.permColumns).map fun i => rd.evalNamed P (.sigma i) 0).toArray⟩
    permutationsEvaluated := #[⟨permComsOf P rd, ((List.range P.permSets).map
      (permEvalsOf P rd)).toArray⟩]
    lookupsEvaluated := #[(P.helpers.mapIdx fun l n =>
      ⟨lookupComsOf P rd l n, lookupEvalsOf P rd l n⟩).toArray]
    trashcansEvaluated := #[((List.range P.trash).map fun i =>
      ⟨⟨rd.ptNamed P (.com (.trash 0 i))⟩, ⟨rd.evalNamed P (.trash 0 i) 0⟩⟩).toArray] }

end Records

/-! ### The relation with the Reference's transcript -/

section Relation
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]

/-- **The Reference's transcript `t` and the typed sponge `s` are in the same state**: same hash,
    same absorbed bytes, and what `t` has not read yet are the wire bytes of the messages that `s`
    has not read yet. -/
structure SameSponge (E : VerifierEnv q G₁ G₂ Gₜ) (H : Halo2.Hash) (t : Transcript)
    (s : Sponge (Fr q) G₁) : Prop where
  /-- The Reference runs with the hash `H`. -/
  hash : t.hash = H
  /-- The absorbed bytes since the last squeeze. -/
  state : t.state = s.state
  /-- The proof bytes are some bytes already read, then the wire bytes of the remaining messages;
      the cursor is between the two. -/
  unread : ∃ done, t.buffer = done ++ msgsWire E s.rest ∧ t.pos = done.size

/-- **What the typed reads have in common with the Reference's first half.**

    `rd` is the result of the typed transcript `transcriptT` on the public inputs `inst` and some
    messages, and `((tr, alg), t₁)` the result of `runUpToAlgebra` on the same inputs and the wire
    bytes of the same messages (`mirror`, `Stages/TranscriptV.lean`, proves the relation).

    The first two fields determine `tr` and `alg`: rewrite with them, and every component is `rfl`
    (`h.trace ▸ rfl : tr.beta = rd.beta`). The last field is for the opening stage: the rest of the
    Reference's run starts at `t₁`, and the typed walk goes on from the same state. -/
structure FirstHalf (E : VerifierEnv q G₁ G₂ Gₜ) (H : Halo2.Hash) (F : Features)
    (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr q) G₁) (inst : Array (Fr q))
    (rd : Reads (Fr q) G₁) (tr : VerifierTrace (Fr q) G₁)
    (alg : Verifier.AlgebraRead (Fr q) G₁) (t₁ : Transcript) : Prop where
  /-- The trace: every commitment before the quotient's limbs, by name, and the challenges of the
      user phases, `theta`, `beta`, `gamma`, the trash challenge, `y`. -/
  trace : tr = traceOf p.protocol vk rd
  /-- The record of `readAlgebra`: the limbs, `x`, `x^(n-1)`, `x^n`, every evaluation by name, the
      evaluation of the public inputs. -/
  algebra : alg = algebraOf p.protocol vk inst rd
  /-- The list of points has the plan's length, so every name of the plan is a position in it. -/
  ptsLength : rd.pts.length = p.protocol.points.length
  /-- The same for the evaluations. -/
  evalsLength : rd.evals.length = p.protocol.evals.length
  /-- The same for the challenges of the user phases. -/
  userLength : rd.user.length = p.protocol.challengePhases.flatten.length
  /-- One evaluation at `x3` for each point set. -/
  qEvalsLength : rd.qEvals.length = p.sets.length
  /-- From `t₁` on: the typed sponge is in a state `s` that is the same as `t₁`; from there the walk
      of the opening argument reads the opening part of `rd` and no message is left. -/
  resume : ∃ s s' : Sponge (Fr q) G₁, SameSponge E H t₁ s ∧
    (openT E.g1 H F.truncatedChallenges p.sets.length).run s = some (rd.opening p.protocol, s') ∧
    s'.rest = []

end Relation

end Midfall.Proofs.Algebra.Stages
