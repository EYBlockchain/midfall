import Midfall.Proofs.Algebra.Stages.Transcript

/-!
# Midfall.Examples.TranscriptWalk: the typed walk of the transcript on a tiny plan

## Purpose
Regression example: the typed walk `transcriptT` is a computable function, and on small messages it
gives what one expects. A definition that always returned `none` would make the theorems about it
true and useless.

## Main definitions
A toy group and codec (`Pt`, `codec`), a hash that counts, and messages.

## Main statements
The `example`s and `#guard`s below.

## Proof strategy
Evaluation.

## Assumptions
None.

## Not covered
Real curve points and Keccak: `test/corpus/TranscriptStage.lean` runs the recorded circuits.

## References
`Midfall/Proofs/Algebra/Stages/Transcript.lean`.
-/

set_option autoImplicit false

namespace Midfall.Examples.TranscriptWalk

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Gen (Plan ProtocolPlan ThetaSlot PlanError QuotientSizes)

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The group: a point is its logarithm. -/
abbrev Pt := Multiplicative (ZMod 17)

/-- A point is written as its logarithm. No example decodes. -/
def codec : G1Codec Pt where
  ofCompressed? := fun _ => none
  toCompressed P := natToBytesBE (ZMod.val (Multiplicative.toAdd P)) 48
  toEip P := natToBytesBE (ZMod.val (Multiplicative.toAdd P)) 128
  ofEip? := fun _ => none

/-- The number of bytes. -/
def count : Halo2.Hash := fun b => BitVec.ofNat 256 b.size

/-- `transcriptT` on the two parts of a plan that it reads (see the example below). -/
def walk (P : ProtocolPlan) (trunc : Bool) (n : ℕ) (inst : Array (Fr 17))
    (ms : List (Msg (Fr 17) Pt)) : Option (Reads (Fr 17) Pt) := do
  let (a, s) ← (firstT codec count P 3 inst).run ⟨Bytes.empty, ms⟩
  let (b, s) ← (openT codec count trunc n).run s
  if s.rest.isEmpty then some (.ofParts a b) else none

/-- The examples are about `transcriptT`. -/
example (p : Plan) (inst : Array (Fr 17)) (ms : List (Msg (Fr 17) Pt)) :
    transcriptT codec count p 3 inst ms =
      walk p.protocol p.input.render.truncatedChallenges p.sets.length inst ms := rfl

/-- One phase without columns and challenges, and nothing else. -/
def nothing : ProtocolPlan where
  k := 1
  advicePhases := [[]]
  challengePhases := [[]]
  helpers := []
  fixedColumns := 0
  permColumns := 0
  permSets := 0
  trash := 0
  limbs := 0
  selectors := []
  rotationLast := 1
  instanceQueries := []
  adviceQueries := []
  fixedQueries := []
  queries := []

/-- One advice column, one challenge, a lookup with two helpers, a trash argument, two limbs. -/
def some' : ProtocolPlan :=
  { nothing with
    advicePhases := [[0]]
    challengePhases := [[0]]
    helpers := [2]
    trash := 1
    limbs := 2
    adviceQueries := [(0, 0)] }

/-- A point and a scalar. -/
def pt (n : ZMod 17) : Msg (Fr 17) Pt := .g1 (.ofAdd n)

/-- The challenges in the order squeezed. -/
def chs (rd : Reads (Fr 17) Pt) : List ℕ :=
  (rd.user ++ [rd.theta, rd.beta, rd.gamma, rd.trash, rd.y, rd.x, rd.x1, rd.x2, rd.x3, rd.x4]).map
    ZMod.val

-- No lookups, no trash, no evaluations, no limbs, no public inputs. theta: 32 + 128 + 32 = 192
-- bytes, 5 modulo 17. Then 32 (15) each time; x3 after one point: 160 (7); x4 after nothing: 32.
#guard nothing.evals.length = 0
#guard (walk nothing true 0 #[] [pt 1, pt 2]).map chs = some [5, 15, 15, 15, 15, 15, 15, 15, 7, 15]
-- Two public inputs: 192 + 64 = 256 bytes, 1 modulo 17. The rest does not change.
#guard (walk nothing true 0 #[4, 0] [pt 1, pt 2]).map chs =
  some [1, 15, 15, 15, 15, 15, 15, 15, 7, 15]
-- One `q` evaluation: x4 after 32 + 32 = 64 bytes, 13.
#guard (walk nothing true 1 #[] [pt 1, .fr 9, pt 2]).map (fun rd => (chs rd).getLast!) = some 13

/-- The messages of `some'` with one point set: advice; multiplicities; two helpers and the running
    sum; trash; two limbs; the evaluations; `f_com`; one `q` evaluation; `pi`. -/
def msgs : List (Msg (Fr 17) Pt) :=
  [pt 1, pt 2, pt 3, pt 4, pt 5, pt 6, pt 7, pt 8] ++ (List.range some'.evals.length).map
    (fun i => .fr (i : ZMod 17)) ++ [pt 9, .fr 10, pt 11]

-- advice, multiplicities, helpers 2, sum, next sum, trash: 7 evaluations.
#guard some'.evals.length = 7
-- user: 192 + 128 = 320 (14); theta 32 (15); beta 160 (7); gamma 32 (15);
-- trash 32 + 3·128 = 416 (8); y 160 (7); x 32 + 256 = 288 (16); x1 32 + 7·32 = 256 (1);
-- x2 32 (15); x3 160 (7); x4 64 (13).
#guard (walk some' true 1 #[] msgs).map chs = some [14, 15, 7, 15, 8, 7, 16, 1, 15, 7, 13]
-- Every value is where its message is.
#guard (walk some' true 1 #[] msgs).map (fun rd =>
  (rd.pts.map fun P => (Multiplicative.toAdd P).val, rd.evals.map ZMod.val,
    rd.qEvals.map ZMod.val)) =
    some ([1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 5, 6], [10])
-- The identity as every point, and 0 as every scalar, are read like others: the same challenges.
#guard (walk some' true 1 #[] (msgs.map fun | .g1 _ => .g1 1 | .fr _ => .fr 0)).map chs =
  some [14, 15, 7, 15, 8, 7, 16, 1, 15, 7, 13]
-- Wrong kinds: one message less, one more, none, and every single message of the other kind.
#guard walk some' true 1 #[] msgs.dropLast |>.isNone
#guard walk some' true 1 #[] (msgs ++ [.fr 0]) |>.isNone
#guard walk some' true 1 #[] [] |>.isNone
#guard (List.range msgs.length).all fun i => (walk some' true 1 #[] (msgs.modify i fun
  | .g1 _ => .fr 0
  | .fr _ => .g1 1)).isNone
-- `x = 0` does not stop the walk (it stops the next stage): with 4 limbs, `x` is after
-- 32 + 512 = 544 = 17 · 32 bytes. `x1` is then after 32 bytes (15).
#guard (walk { nothing with limbs := 4 } true 0 #[] (List.replicate 6 (pt 1))).map
  (fun rd => (rd.x.val, rd.x1.val)) = some (0, 15)
-- `theta = 0`: with 11 public inputs it is after 192 + 352 = 544 bytes.
#guard (walk nothing true 0 (Array.replicate 11 0) [pt 1, pt 2]).map (·.theta.val) = some 0
-- The cut of `x3`: 2^128 + 5 is 5 when cut.
#guard cutX3 true ((2 ^ 128 + 5 : ℕ) : Fr r) = 5
#guard cutX3 false ((2 ^ 128 + 5 : ℕ) : Fr r) = ((2 ^ 128 + 5 : ℕ) : Fr r)
#guard cutX3 true ((2 ^ 128 - 1 : ℕ) : Fr r) = ((2 ^ 128 - 1 : ℕ) : Fr r)

end Midfall.Examples.TranscriptWalk
