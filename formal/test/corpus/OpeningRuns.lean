import Corpus
import ToyPairing
import Midfall.Proofs.Algebra.Stages.OpeningGroups

/-!
# OpeningRuns: the typed opening block and the Reference on one circuit

## Purpose
Runs `openingT` (`Midfall/Proofs/Algebra/Stages/Opening.lean`) and the Reference's
`multiPrepare` on the same messages, over the group of `ToyPairing` (a point is its logarithm),
for every circuit of `corpus/pin-outputs` that the planner accepts, and compares the two points.
On the way it evaluates the three equations of `QueriesMatch` on the queries of `linearizeAt`.

The programs `StageOpening.lean` and `StageOpeningCode.lean` run them.

## Main definitions
* `Halves`: a run of the Reference cut at the phases of `multiPrepare`.
* `readsOf`, `quotOf`: the typed values that the earlier stages give, read off that run.
* `openingChecks`: the comparisons for one circuit and one hash.
* `fixedAt`: a hash that gives a chosen challenge for `x` and for `x3`: the edge cases.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `ToyPairing`.

## References
docs/STAGES.md §6, group V6.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Reference Midfall.Lowering
open Midfall.Gen Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs (rotPoint)

/-- A run of the Reference: after the first half, the queries, and the three phases. -/
structure Halves where
  /-- The trace of the first half. -/
  tr : VerifierTrace (Fr r) Toy
  /-- The values read by the first half. -/
  alg : Verifier.AlgebraRead (Fr r) Toy
  /-- The queries. -/
  qs : Array (VerifierQuery (Fr r) Toy)
  /-- The point sets and the batched polynomials, or why there are none. -/
  a : Except Fault (MultiPrepare.PhaseA (Fr r) Toy)
  /-- The two points, or why there are none. -/
  dual : Except Fault (DualMSM (Fr r) Toy Toy Toy × Nat)

/-- The fault as a text. -/
def faultText : Fault → String
  | .panic s => s!"panic {s}"
  | .error .opening => "error opening"
  | .error _ => "error"

/-- Run the Reference in its parts. -/
def halves (H : Hash) (F : Features) (vk : VerifyingKey (Fr r) Toy) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) Toy)) : Except String Halves := do
  let E := toyEnv
  let ((tr, alg), t₁) ← (runUpToAlgebra E H F vk inst (msgsWire E ms)).mapError faultText
  let qs ← (linearizeAt E F vk inst tr alg).mapError faultText
  let a := (phaseA (G₂ := Toy) (Gₜ := Toy) E.g1 E.field F false qs).run t₁
  let dual := ((Pcs.kzg (G₂ := Toy) (Gₜ := Toy) E.g1 E.field F false).multiPrepare qs).run t₁
  return { tr, alg, qs, a := a.map (·.1), dual := dual.map fun (g, t) => (g, t.buffer.size - t.pos) }

/-- The typed values of the transcript, from the messages, the challenges of the first half, and
    the four challenges of the opening. -/
def readsOf (p : Plan) (ms : List (Msg (Fr r) Toy)) (h : Halves) (x1 x2 x3 x4 : Fr r) :
    Reads (Fr r) Toy :=
  let pts := ms.filterMap fun | .g1 P => some P | .fr _ => none
  let frs := ms.filterMap fun | .fr z => some z | .g1 _ => none
  let n := p.protocol.evals.length
  { pts, evals := frs.take n, qEvals := frs.drop n, user := h.tr.challenges.toList
    theta := h.tr.theta, beta := h.tr.beta, gamma := h.tr.gamma, trash := h.tr.trashChallenge
    y := h.tr.y, x := h.alg.x, x1, x2, x3, x4 }

/-- The typed values of the quotient block, read off the linear combination of the last query:
    its evaluation, and for each simple selector the scalar of its commitment, 0 if none. -/
def quotOf (p : Plan) (qs : Array (VerifierQuery (Fr r) Toy)) : Quot (Fr r) :=
  match qs.back? with
  | some ⟨_, _, .linear _ ss ls, e⟩ =>
      { eval := e
        buckets := p.protocol.selectors.map fun c =>
          (((ss.toList.zip ls.toList).find? fun (_, l) => l == .fixed c).map (·.1)).getD 0 }
  | _ => ⟨0, []⟩

/-- The challenges `x1`, `x2`, `x3` (cut) and `x4` of a run, also when the opening fails: the
    transcript is run again without the algebra. -/
def lastChallenges (H : Hash) (F : Features) (vk : VerifyingKey (Fr r) Toy)
    (inst : Array (Fr r)) (ms : List (Msg (Fr r) Toy)) (sets : Nat) :
    Except String (Fr r × Fr r × Fr r × Fr r) := do
  let E := toyEnv
  let (_, t₁) ← (runUpToAlgebra E H F vk inst (msgsWire E ms)).mapError faultText
  let m : TranscriptM (Fr r × Fr r × Fr r × Fr r) := do
    let x1 : Fr r ← tmSqueezeChallenge
    let x2 : Fr r ← tmSqueezeChallenge
    let _ ← tmRead (hashableG1 E.g1)
    let x3 : Fr r ← tmSqueezeChallenge
    let _ ← (List.range sets).mapM fun _ => tmRead (hashableFr (p := r))
    let x4 ← tmSqueezeChallenge
    return (x1, x2, if F.truncatedChallenges then truncate frFc.numBits x3 else x3, x4)
  let (v, _) ← (m.run t₁).mapError faultText
  return v

/-- Pseudo-random messages of the given kinds. -/
def msgsOf (seed : Nat) (K : List WireSlot) : List (Msg (Fr r) Toy) :=
  K.zipIdx.map fun (k, i) =>
    let z : Fr r := frOfDigest (keccak256 (natToBytesBE (seed * 1000000 + i) 32))
    match k with
    | .g1 => .g1 (.ofAdd z)
    | .fr => .fr z

/-- A key over the toy group. -/
def keyOf (vk : VerifyingKey (Fr r) Bytes) : VerifyingKey (Fr r) Toy :=
  vk.mapG fun b => .ofAdd (frOfDigest (keccak256 b))

/-- What a run gives. -/
inductive Outcome
  /-- The Reference and `openingT` give the same two points. -/ | same
  /-- Both fail; the Reference's fault. -/ | bothFail (why : String)
  /-- They differ. -/ | differ (why : String)
  deriving Repr

/-- `Wf` can be computed. -/
instance (m : MSMKZG (Fr r) Toy) : Decidable m.Wf := by unfold MSMKZG.Wf; infer_instance

/-- **`Grouped`**, the relation of task V6a, computed for the groups of these queries. -/
def groupedB (p : Plan) (vk : VerifyingKey (Fr r) Toy) (rd : Reads (Fr r) Toy) (q : Quot (Fr r))
    (lin : Fr r × Fr r) (qs : Array (VerifierQuery (Fr r) Toy)) : Bool :=
  match constructIntermediateSets (kzgCommitBeq (G₂ := Toy) (Gₜ := Toy)) qs with
  | .error _ => false
  | .ok (cm, ps) =>
      (cm.all fun cd => cd.setIndex < ps.size) &&
      decide ((sortedSets ps).map (fun i => ps.getD i #[]) =
        p.sets.map fun S => (S.rots.map (rotPoint vk rd.x)).toArray) &&
      decide ((sortedSets ps).map (fun i => (cm.toList.filter (·.setIndex == i)).map fun cd =>
          (refValue cd.commitment, cd.evals.toList)) =
        p.sets.map fun S => S.coms.map fun c => (some (comT p vk rd q lin c),
          S.rots.map (evalT p rd q c)))

/-- **One circuit, one hash, one list of messages.** The names of the equations that fail, and the
    outcome. -/
def openingChecks (p : Plan) (H : Hash) (ms : List (Msg (Fr r) Toy)) :
    Except String (List String × Outcome) := do
  let vk := keyOf p.input.vk
  let F := Features.of p.input.render
  let inst := (Array.range p.ni).map fun i => ((i * i + 7 : Nat) : Fr r)
  let h ← halves H F vk inst ms
  let (x1, x2, x3, x4) ← lastChallenges H F vk inst ms p.sets.length
  let rd := readsOf p ms h x1 x2 x3 x4
  let q := quotOf p h.qs
  let lin : Fr r × Fr r := (h.alg.splittingFactor, 1 - h.alg.xn)
  let P := p.protocol
  let bad := (if h.qs.toList.map Schedule.seen = P.queries.map (fun s => (s.1, rotPoint vk rd.x s.2))
      then [] else ["seen"]) ++
    (if h.qs.toList.map (·.eval) = P.queries.map (fun s => evalT p rd q s.1 s.2)
      then [] else ["evals"]) ++
    (if h.qs.toList.map (fun v => refValue v.commitment) =
        P.queries.map (fun s => some (comT p vk rd q lin s.1)) then [] else ["coms"]) ++
    (match h.a with
      | .ok a => (if a.pointSets = setPointsT p vk rd.x then [] else ["point sets"]) ++
          (if a.qEvalSets = setEvalsT p rd q then [] else ["batched evaluations"]) ++
          (if a.qComs.toList.map MSMKZG.eval = p.sets.map (setComT p vk rd q lin) ∧
              a.qComs.all (fun m => decide m.Wf) then [] else ["batched commitments"]) ++
          (if groupedB p vk rd q lin h.qs then [] else ["Grouped"])
      | .error _ => [])
  let mine := openingT p vk (Multiplicative.ofAdd (1 : ZMod r)) rd q lin
  let out := match h.dual, mine with
    | .ok (g, left), some k =>
        if left ≠ 0 then .differ s!"{left} bytes left"
        else if g.left.eval = k.lhs ∧ g.right.eval = k.rhs then .same else .differ "points"
    | .error f, none => .bothFail (faultText f)
    | .ok _, none => .differ "only the Reference has a value"
    | .error f, some _ => .differ s!"only openingT has a value: {faultText f}"
  return (bad, out)

/-- Keccak, but `d` on inputs of `n` bytes. -/
def fixedAt (l : List (Nat × Nat)) : Hash := fun b =>
  match l.lookup b.size with
  | some d => (d : H256)
  | none => keccak256 b

/-- The plan of a circuit; its quotient program has size 0, which only moves addresses. -/
def planOf (I : GenInput) : Except PlanError Plan := Plan.of I ⟨0, 0, 0, 0, 0⟩

/-- The hashes tried: keccak; `x = 0`; `x = x3 = 5`: then `x3` is the point of the rotation 0. -/
def hashes (p : Plan) : List (String × Hash) :=
  let sx := 32 + g1EipWidth * p.protocol.limbs
  let s3 := 32 + g1EipWidth
  [("keccak", keccak256), ("x = 0", fixedAt [(sx, 0)]), ("x = x3 = 5", fixedAt [(sx, 5), (s3, 5)]),
   ("x = 0, x3 = 0", fixedAt [(sx, 0), (s3, 0)]), ("x3 = 0", fixedAt [(s3, 0)])]

/-- The messages with every point replaced by the identity. -/
def identities (ms : List (Msg (Fr r) Toy)) : List (Msg (Fr r) Toy) :=
  ms.map fun | .g1 _ => .g1 1 | m => m

/-! ### Edge cases over a field of 17 elements

The functions of the Reference that the typed opening uses, where the inputs are at an edge.
`openingT` itself is fixed to the scalar field of BLS12-381; its edge cases are run by the two programs. -/

section Small

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- `MultiPrepare.fEval` over 17 elements, `x2 = 6`; `none` for a failure. -/
def small (pts evals : Array (Array (Fr 17))) (qs : List (Fr 17)) (x3 : Fr 17) : Option Nat :=
  match MultiPrepare.fEval pts evals qs 6 x3 with
  | .ok v => some v.val
  | .error _ => none

-- one set, one point: (q - e) / (x3 - x) = (5 - 3) / (3 - 1) = 1
#guard small #[#[1]] #[#[3]] [5] 3 == some 1
-- `x3` is the point; `x3` is the second point of a set
#guard small #[#[1]] #[#[3]] [5] 1 == none
#guard small #[#[1, 2]] #[#[3, 4]] [5] 2 == none
-- a set with a repeated point, also when both evaluations agree
#guard small #[#[2, 2]] #[#[3, 4]] [5] 7 == none
#guard small #[#[0, 0]] #[#[3, 3]] [5] 7 == none
-- the points 0 and `x3 = 0`
#guard small #[#[0]] #[#[3]] [5] 0 == none
#guard small #[#[1]] #[#[3]] [5] 0 == some 15
-- the bad set is the second one: the whole computation fails
#guard small #[#[1], #[3, 4]] #[#[3], #[5, 6]] [5, 7] 4 == none
-- the first set is multiplied by `x2^0`, the second by `x2^1`: 1 + 6 * 1
#guard small #[#[1], #[1]] #[#[3], #[3]] [5, 5] 3 == some 7
-- no set
#guard small #[] #[] [] 3 == some 0
-- fewer evaluations at `x3` than sets: a set is dropped without an error (why the length is an
-- explicit fact, `FirstHalf.qEvalsLength`, `RepOpenIn.qEvalsLength`)
#guard small #[#[1], #[3]] #[#[3], #[5]] [5] 3 == some 1
-- the powers of a challenge: the power 0 is 1 also for the challenge 0
#guard ((List.range 3).map (powT true 0)) == [1, 0, 0]
#guard ((List.range 3).map (powT false 0)) == [1, 0, 0]
-- the cut keeps the low 128 bits of the power, not of the challenge before it is multiplied
#guard powT true (2 ^ 127 + 2 ^ 100) 1 == 2 ^ 127 + 2 ^ 100
#guard powT true (2 ^ 70 + 1) 2 == 2 ^ 71 + 1
#guard powT false (2 ^ 70 + 1) 2 == 2 ^ 140 + 2 ^ 71 + 1

end Small

end Midfall.Corpus
