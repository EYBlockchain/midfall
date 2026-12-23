import QuotientProgram
import Midfall.Gen.Names
import Midfall.Gen.Plan.Key

/-!
# PlanCheck: the planner against the contracts Rust recorded

## Purpose
For every recorded circuit of the version 1 profile: compute the plan from the key, print from it
the two contracts, and compare them with the recorded ones byte for byte. The key contract is
compared as a whole. The verifier is compared as a whole except for one part, the quotient block,
which another planner makes; here a marker line stands in its place.

    .lake/build/bin/midfall-corpus --plan corpus/pin-outputs [name …]

The text cannot show everything, so the plan is also compared with the recorded counts, with the
read schedule of the Reference verifier, and with itself. Last, one wrong input for each reason of a
refusal shows that the planner refuses it, with that reason; and some wrong plans show that the
comparison of the texts can fail.

## Main definitions
* `codeOf`: the quotient's part of the key, from Rust's record (its sizes: `sizesOf`).
* `countChecks`, `scheduleChecks`, `addressChecks`: the comparisons that are not on the text.
* `verifierDiff`, `keyDiff`: the comparisons of the two texts.
* `movedLines`, `traceEnds`, `raisedDiff`: the text of the raised layout, which Rust does not have,
  against that of `pin`.
* `wrongPlans`: plans that the comparison of the text must find wrong.
* `refusals`: the wrong inputs.
* `planMain`: the run.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
* From Rust's record are taken: the quotient's program and constants, the gaps and tails (for the
  number of powers of `y`), the hash of the certificate, and which helper functions of the quotient
  the text defines. Nothing else is read from the text.
* No file has the size of the interpreter's stack; it is 0 here. It enters only
  `TRACE_U256_MPTR`, through a maximum. A circuit whose text depended on it would differ.
* `ethereum-signature` is outside version 1, and the planner must refuse it with `countsAgree` and
  nothing else. Its plan without that check is compared like the others: this shows that the rest
  of the planner is right for it.

## References
`corpus/pin-outputs/MANIFEST.md`; `docs/SKELETON.md` §5, §8.4; PLAN §3 decisions 61, 65.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance
open Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Reference

/-- A comparison: its name, and the difference if there is one. -/
abbrev Check := String × Option String

/-- Two values must be equal. -/
def same {α : Type} [BEq α] [Repr α] (name : String) (mine want : α) : Check :=
  (name, if mine == want then none else some s!"computed {repr mine}, expected {repr want}")

/-- A fact must hold. -/
def holds (name : String) (b : Bool) : Check := (name, if b then none else some "does not hold")

/-- The recorded program as a part of the key. -/
def codeOf (rec : Recorded) (certHash : Nat) : QuotientCode where
  consts := rec.consts
  program := ⟨rec.bytes.toArray⟩
  certHash

/-! ### Counts, schedule, addresses -/

/-- **The recorded counts of evaluations** (`proof_evaluation_counts.json`), against the names in
    the plan's list of evaluations. -/
def countChecks (c : Case) (P : ProtocolPlan) (counts : JValue) : Except String (List Check) := do
  let n (f : CommitSlot → Bool) := P.evals.countP fun e => f e.1
  let mine : List (String × Nat) := [
    ("advice", n fun | .advice .. => true | _ => false),
    ("committed_instance", n fun | .instance_ .. => true | _ => false),
    ("computed_instance", c.input.vk.cs.instanceQueries.size - P.instanceQueries.length),
    ("dummy", 0),
    ("fixed", n fun | .fixed _ => true | _ => false),
    ("lookup_accumulator", n fun | .lookupAcc .. => true | _ => false),
    ("lookup_helper", n fun | .lookupHelper .. => true | _ => false),
    ("lookup_multiplicity", n fun | .lookupM .. => true | _ => false),
    ("permutation_common", n fun | .sigma _ => true | _ => false),
    ("permutation_product", n fun | .permProduct .. => true | _ => false),
    ("permutation_sets", P.permSets),
    ("simple_selector_fixed", c.input.vk.cs.fixedQueries.size - P.fixedQueries.length),
    ("trash", n fun | .trash .. => true | _ => false)]
  mine.mapM fun (k, v) => return same s!"count {k}" v (← jNat counts k)

/-- The opening queries in the Rust generator's order (`protocol/mod.rs:494-551`): as the
    verifier's, but the three queries of a permutation product stay together. -/
def generatorQueries (P : ProtocolPlan) : List Schedule.QueryShape :=
  let isProduct (q : Option CommitSlot × Int) : Bool :=
    match q.1 with | some (.permProduct ..) => true | _ => false
  let before := P.queries.takeWhile (!isProduct ·)
  let after := (P.queries.drop before.length).dropWhile isProduct
  (before ++ (P.permEvals 0 P.permSets).map (fun e => (some e.1, e.2)) ++ after).map
    fun q => (q.1, .value q.2)

/-- **The plan's names against the read schedule of the Reference verifier**, and the two orders of
    the queries. `counts` is false for a key outside `CountsAgree`: the verifier's schedule is then
    another one, and only the generator's plan can be compared. -/
def scheduleChecks (I : GenInput) (p : Plan) (counts : Bool) : List Check :=
  let F := Features.of I.render
  let P := p.protocol
  let g (n : Nat) := List.replicate n Lowering.WireSlot.g1
  let s (n : Nat) := List.replicate n Lowering.WireSlot.fr
  let coms := P.commitments.length + P.limbs
  let kinds := g coms ++ s P.evals.length ++ g 1 ++ s p.sets.length ++ g 1
  [ holds "schedule" (!counts || schedule I.vk F == kinds),
    holds "cut" (!counts || scheduleCut I.vk F == coms + P.evals.length),
    holds "repacking plan" ((schedulePlan I.vk F).slots == kinds),
    same "number of points" P.points.length (coms + 2),
    same "point sets in the generator's order"
      ((pointSets I.vk P.rotations (generatorQueries P)).toOption) (some p.sets) ]

/-- **The addresses**: the plan's own conditions, and the sections of the calldata against the sum
    of the sizes of the messages before them. -/
def addressChecks (p : Plan) : List Check :=
  let P := p.protocol
  let m := p.layout
  let slots := (schedulePlan p.input.vk (Features.of p.input.render)).slots
  let at' (n : Nat) : Nat := proofCptr + ((slots.take n).map fun
    | .g1 => g1Bytes
    | .fr => 32).sum
  let coms := P.commitments.length
  let cut := coms + P.limbs + P.evals.length
  let refs := p.sets.flatMap fun s => s.coms.flatMap fun c => s.rots.map fun r => (c, r)
  let regions := P.commitments.map (comRef m P ∘ some)
  [ holds "the opening schedule is well formed" p.opening.wf,
    holds "every opened value is in the proof" (refs.all fun
      | (some s, r) => P.evals.contains (s, r)
      | (none, r) => r == 0),
    holds "every query is in a point set" (P.queries.all refs.contains),
    holds "as many opened values as queries" (refs.length == P.queries.length),
    holds "the commitments fill their region" ((List.range coms).all fun i =>
      regions.contains (.point (m.commsBase + g1Bytes * i))),
    same "limbs in memory" m.quotientLimbBase (m.commsBase + g1Bytes * coms),
    same "limbs in calldata" m.limbsCptr (at' coms),
    same "evaluations in calldata" m.evalsCptr (at' (coms + P.limbs)),
    same "f_com in calldata" m.fComCptr (at' cut),
    same "q_evals in calldata" m.qEvalsCptr (at' (cut + 1)),
    same "pi in calldata" m.piCptr (at' (cut + 1 + p.sets.length)),
    same "end of the proof" m.numInstanceCptr (at' slots.length) ]

/-! ### The texts -/

/-- The first line that differs. -/
def lineDiff (mine file : List String) : Option String :=
  if mine == file then none else
  (List.range (max mine.length file.length)).findSome? fun i =>
    if mine[i]? == file[i]? then none
    else some s!"line {i + 1}: computed {repr mine[i]?}, recorded {repr file[i]?}"

/-- The line in the place of the quotient block. -/
def markerText : String := "the quotient block"

/-- A quotient part without content, but with the helpers that the recorded text defines. -/
def noQuotient (text : String) : QuotientBlock where
  helpers := [qPow5PF, qLimb7PF false, qLimb7PF true].filter fun f =>
    (text.splitOn s!"function {f.name}(").length ≠ 1
  cfg := { base := 0, pre := [], chead := 0, ndata := 0, yIdx := 0, nsel := 0, ngap := 0, npow := 0
           nstack := 0, tail := #[], nident := 0 }
  prog := []
  parts := { inline := [], native := fun _ => [], trash := [], tails := [], quotEval := 0 }

/-- **The verifier's text against the recorded one**, outside the quotient block: the number of
    equal lines, the lines of the recorded quotient block, and the difference if there is one. The
    text left over must begin and end as a quotient block does. -/
def verifierDiff (p : Plan) (codehash certHash : Nat) (text : String) :
    Nat × Nat × List Check :=
  let M := p.main codehash certHash (noQuotient text).section
  -- the quotient block is the seventh part from the end (`MainPlan.parts`)
  let parts := M.parts.set (M.parts.length - 7) (.gap [.comment markerText])
  let ls := shellLines (p.shell codehash certHash []) (partsCst parts)
  let mine := solLines ls
  let file := text.splitOn "\n"
  let before := mine.takeWhile fun l => (l.trimAscii.toString) ≠ "// " ++ markerText
  let after := mine.drop (before.length + 1)
  let rest := file.length - after.length
  let block := (file.take rest).drop before.length
  let first := (linesL 12 (toCstL [M.quotient.code])).head?
  (before.length + after.length, block.length,
   [ ("verifier before the quotient block", lineDiff before (file.take before.length)),
     ("verifier after the quotient block", lineDiff after (file.drop rest)),
     holds "the rest is the quotient block"
       (block.head? == first && block.getLast? == some "            }"),
     ("names", (badNames ls).head?.map fun n => s!"{repr n} is not declared so"),
     holds "names are declared once" (decide ((constTable ls).map (·.1)).Nodup) ])

/-- **The key contract**, against the recorded one: its hash, its number of lines, and the
    difference if there is one. -/
def keyDiff (p : Plan) (code : QuotientCode) (text : String) :
    Except String (Nat × Nat × Check) := do
  let K ← p.keyPlan code
  let file := text.splitOn "\n"
  return (codehashOf keccak256 K, file.length,
    ("key contract", lineDiff (solLines (keyLines K)) file))

/-- **Wrong plans, which the comparisons must find different**: a program of one word more, a public
    input more, the point sets in another order, one blinding row more, another accumulator, two
    advice columns exchanged. -/
def wrongPlans (p : Plan) : List (String × Plan) :=
  let withP (f : ProtocolPlan → ProtocolPlan) := { p with protocol := f p.protocol }
  let withI (f : GeneratorConfig → GeneratorConfig) :=
    { p with input := { p.input with config := f p.input.config } }
  let swap : List Nat → List Nat
    | a :: b :: l => b :: a :: l
    | l => l
  [ ("program length", { p with quotient := { p.quotient with len := p.quotient.len + 32 } }),
    ("public inputs", withI fun g => { g with numInstances := g.numInstances + 1 }),
    ("point sets", { p with sets := p.sets.reverse }),
    ("blinding rows", withP fun P => { P with rotationLast := P.rotationLast + 1 }),
    ("accumulator", withI fun g => { g with accumulator := some ⟨0, 7, 56, .pointPair⟩ }),
    ("advice columns", withP fun P => { P with advicePhases := P.advicePhases.map swap }) ]

/-- The wrong plans that the comparison of the verifier's text does not find. They are printed with
    the hashes of the right contract, so that the pinned hash is not what differs. -/
def missedPlans (p : Plan) (codehash certHash : Nat) (text : String) : List String :=
  (wrongPlans p).filterMap fun (n, p') =>
    if (verifierDiff p' codehash certHash text).2.2.all (·.2.isNone) then some n else none

/-! ### The raised layout -/

/-- A line cut at its hexadecimal numerals: the texts between them, and their values. -/
def hexParts (l : String) : List String × List Nat :=
  let ps := l.splitOn "0x"
  let cut := ps.tail.map fun s =>
    let d := s.toList.takeWhile fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
    (String.ofList d, String.ofList (s.toList.drop d.length))
  (ps.headD "" :: cut.map (·.2), cut.map fun x => (hexNat ("0x" ++ x.1)).getD 0)

/-- **The lines of the raised layout against those of `pin`.** Without the two guards, the two texts
    have the same lines, except that every numeral that differs is `up` higher. Two exceptions: the
    input of the accumulator's multiplication when it is at the floor `0x7000` (`floor`), which
    cannot be higher than the others are; and the pairs of `other`, numerals that differ in another
    way. The number is that of the lines that differ. -/
def movedLines (up floor : Nat) (other : List (Nat × Nat)) (low high : List String) :
    Nat × List Check :=
  let guard := linesL 12 (toCstL (guardPC .raised))
  let rest := high.filter (!guard.contains ·)
  let ok (a b : String) : Bool :=
    let (s, m) := hexParts a
    let (t, n) := hexParts b
    s == t && m.length == n.length && (m.zip n).all fun (x, y) =>
      y == x || y == x + up || other.contains (x, y) ||
        (floor == 0x7000 && x ≥ floor && x < y && y < x + up)
  let pairs := low.zip rest
  (pairs.countP fun x => x.1 != x.2,
   [ same "raised: two guards" (high.length - rest.length) (2 * guard.length),
     same "raised: number of lines" rest.length low.length,
     ("raised: a line that differs otherwise", (pairs.find? fun x => !ok x.1 x.2).map fun x =>
       s!"{repr x.1} and {repr x.2}") ])

/-- **The end of generated memory in the two layouts**, the constant `TRACE_U256_MPTR`: a pair for
    `movedLines`. Its value is a maximum over all regions, and one term starts at the floor `0x7000`
    (`LayoutPlan.traceMptr`), also in a contract without an accumulator. When that term is the
    largest in `pin`, the constant is less than `up` higher. Only trace builds use it. -/
def traceEnds (up : Nat) (p q : Plan) : (Nat × Nat) × Check :=
  let (a, b) := (p.layout.traceMptr, q.layout.traceMptr)
  ((a, b), holds "raised: the end of generated memory"
    (b == a + up || (a ≥ 0x7000 && a ≤ b && b < a + up)))

/-- **The raised layout against the `pin` layout** (SPEC §9.1), outside the quotient block, whose
    program holds addresses (`BuildCheck.lean` compares the whole contracts): `movedLines`, with
    `0x1000 - 0x80` as the distance. -/
def raisedDiff (p : Plan) (codehash certHash : Nat) (text : String) : Nat × List Check :=
  let lines (p : Plan) : List String :=
    let M := p.main codehash certHash (noQuotient text).section
    let parts := M.parts.set (M.parts.length - 7) (.gap [.comment markerText])
    solLines (shellLines (p.shell codehash certHash []) (partsCst parts))
  let up := lowBase .raised - lowBase .pin
  let q : Plan :=
    { p with input := { p.input with render := { p.input.render with layout := .raised } } }
  let floor := (p.acc.map (·.scratchPtr)).getD 0
  let (ends, endsOk) := traceEnds up p q
  let (n, moved) := movedLines up floor [ends] (lines p) (lines q)
  (n, moved ++
   [ holds "raised: another distance is found"
       ((movedLines (up - 32) floor [ends] (lines p) (lines q)).2.any (·.2.isSome)), endsOk ] ++
   [ same "raised: the payload" q.layout.vkMptr (p.layout.vkMptr + up),
     holds "raised: no numeral of the low window" (p.input.render.layout == .pin &&
       (constTable (shellLines (q.shell codehash certHash []) [])).all fun c =>
         !(c.1.endsWith "_MPTR") || c.2 ≥ lowBase .raised) ])

/-- The circuit that the wrong plans and the wrong inputs are made from. It has no accumulator, more
    than one point set, a permutation, a lookup and a trash argument. -/
def controlCircuit : String := "poseidon"

/-- **All comparisons of one plan.** The first component is a summary. -/
def planChecks (c : Case) (p : Plan) (rec : Recorded) (certHash : Nat) (counts : JValue)
    (agree : Bool) : Except String (String × List Check) := do
  let (codehash, kl, key) ← keyDiff p (codeOf rec certHash) c.key
  let (n, q, ver) := verifierDiff p codehash certHash c.verifier
  let sets := p.sets.map fun s => (s.rots.length, s.coms.length)
  let (moved, raised) := raisedDiff p codehash certHash c.verifier
  return (s!"verifier {n} lines and {q} of the quotient block, key {kl} lines, point sets {sets}, \
      raised layout {moved} lines",
    (← countChecks c p.protocol counts) ++ scheduleChecks c.input p agree ++ addressChecks p ++
      ver ++ raised ++ [key] ++ if c.name = controlCircuit then
        [same "wrong plans not found" (missedPlans p codehash certHash c.verifier) []] else [])

/-- The recorded circuits outside version 1, with the refusal that is expected. -/
def expectedRefusals : List (String × PlanError) := [("ethereum-signature", .countsAgree)]

/-- **One circuit**: the report, and the comparisons. -/
def planCase (c : Case) (rec : Recorded) (certHash : Nat) (counts : JValue) :
    Except String (String × List Check) := do
  let q := sizesOf rec
  match Plan.of c.input q, expectedRefusals.lookup c.name with
  | .ok p, none => planChecks c p rec certHash counts true
  | .error e, some e' =>
      if e ≠ e' then throw s!"refused with {repr e}, expected {repr e'}"
      let some p := uncheckedPlan c.input q | throw "no point sets"
      let (s, l) ← planChecks c p rec certHash counts false
      return (s!"refused with {repr e}, as expected; without this check: {s}", l)
  | .ok _, some e => throw s!"accepted, but expected the refusal {repr e}"
  | .error e, none => throw s!"refused: {repr e}"

/-! ### The refusals -/

/-- Replace the constraint system. -/
def withCs (f : ConstraintSystem (Fr r) → ConstraintSystem (Fr r)) (I : GenInput) : GenInput :=
  { I with vk := { I.vk with cs := f I.vk.cs } }

/-- Replace the domain. -/
def withDomain (f : EvaluationDomain (Fr r) → EvaluationDomain (Fr r)) (I : GenInput) : GenInput :=
  { I with vk := { I.vk with domain := f I.vk.domain } }

/-- Give the key the degree of its changed constraints. -/
def withDegree (I : GenInput) : GenInput :=
  let d := (I.vk.cs.degree.toOption).getD 0
  withDomain (fun D => { D with quotientPolyDegree := d - 1 }) { I with vk := { I.vk with
    csDegree := d } }

/-- An advice query. -/
def adviceQ (c : Nat) (i : Int) : Column × Rotation := (⟨c, .advice ⟨⟨0⟩⟩⟩, .value i)
/-- A fixed query. -/
def fixedQ (c : Nat) (i : Int) : Column × Rotation := (⟨c, .fixed⟩, .value i)

/-- **One wrong input for each reason of a refusal** (for `keyShape`, one for each name), made from
    a right input by one change. -/
def refusals (I : GenInput) : List (GenInput × PlanError) :=
  let cs := I.vk.cs
  let advice (qs : List (Column × Rotation)) := withCs (fun cs =>
    { cs with adviceQueries := cs.adviceQueries ++ qs }) I
  let shape (what : String) (J : GenInput) := (J, PlanError.keyShape what)
  let instQ : Column × Rotation := (⟨9, .instance⟩, .cur)
  let steep : Expression (Fr r) :=
    (List.range 40).foldl (fun e _ => .product e (.advice ⟨some 0, 0, .cur, ⟨0⟩⟩)) (.constant 1)
  let lookup : LogupBatchedArgument (Fr r) :=
    { name := "", selector := .constant 1, inputExpressions := #[#[steep]]
      tableExpressions := #[.constant 1] }
  let P := ProtocolPlan.ofKey I.vk (Features.of I.render)
  let opened := (P.fixedQueries.headD (0, 0)).1
  let more := Array.range 70
  let zeroPoint : Array UInt8 := Array.replicate g1Bytes 0
  let wide := withCs (fun cs =>
      let n := cs.numFixedColumns
      { cs with numFixedColumns := n + 70
                fixedQueries := cs.fixedQueries ++ more.map fun i => fixedQ (n + i) 0 })
    { I with vk := { I.vk with
        fixedCommitments := I.vk.fixedCommitments ++ more.map fun _ => ⟨zeroPoint⟩ } }
  [ ({ I with render := { I.render with vk := .embedded } }, .profile),
    (withCs (fun cs => { cs with numAdviceColumns := 0 }) I, .noAdvice),
    (withCs (fun cs => { cs with numInstanceColumns := 1 }) I, .instanceColumns),
    (withCs (fun cs => { cs with instanceQueries := #[(⟨1, .instance⟩, .next)] }) I,
      .rotatedInstance),
    ({ I with config := { I.config with accumulator := some ⟨I.ni, 7, 56, .pointPair⟩ } },
      .accumulator),
    shape "number of rows" (withDomain (fun D => { D with n := D.n + 1 }) I),
    shape "fixed commitments" { I with vk := { I.vk with fixedCommitments := #[] } },
    shape "size of a commitment" { I with vk := { I.vk with
      fixedCommitments := I.vk.fixedCommitments.map fun _ => ⟨#[1]⟩ } },
    shape "size of an SRS point" { I with srs := { I.srs with g2 := ⟨#[1]⟩ } },
    shape "advice phases" (withCs (fun cs => { cs with adviceColumnPhase := #[] }) I),
    shape "challenge phases" (withCs (fun cs => { cs with challengePhase := #[⟨0⟩] }) I),
    shape "simple selectors" (withCs (fun cs => { cs with
      selectorFlags := cs.selectorFlags.push ⟨true, none⟩ }) I),
    shape "advice queries" (advice [adviceQ cs.numAdviceColumns 0]),
    shape "instance queries" (withCs (fun cs => { cs with
      instanceQueries := cs.instanceQueries.push instQ }) I),
    shape "fixed queries" (withCs (fun cs => { cs with
      fixedQueries := cs.fixedQueries.push (fixedQ cs.numFixedColumns 0) }) I),
    shape "no commitment" (withCs (fun cs => { cs with
        numFixedColumns := 0, fixedQueries := #[], selectorFlags := #[]
        permutation := ⟨#[]⟩ })
      { I with vk := { I.vk with fixedCommitments := #[], permutation := ⟨#[]⟩ } }),
    (withDomain (fun D => { D with omega := D.omega * D.omega
                                   omegaInv := D.omegaInv * D.omegaInv }) I, .domain),
    (withDomain (fun D => { D with omegaInv := 1 }) I, .domain),
    (withDomain (fun D => { D with barycentricWeight := 1 }) I, .domain),
    (withCs (fun cs => { cs with permutation := ⟨cs.permutation.columns.push
      { index := cs.numFixedColumns, columnType := .fixed }⟩ }) I, .permutationQuery),
    ({ I with config := { I.config with numInstances := 175 } }, .lagrangeTable 0),
    (withCs (fun cs => { cs with numChallenges := 1, challengePhase := #[⟨1⟩] }) I,
      .challengePhase),
    ({ I with vk := { I.vk with csDegree := I.vk.csDegree + 1 } }, .degree),
    (withDegree (withCs (fun cs => { cs with lookups := #[lookup] }) I), .lookupChunks 0),
    (withCs (fun cs => { cs with numAdviceQueries := #[2 ^ 31] }) I, .blindingFactors),
    (withCs (fun cs => { cs with fixedQueries := cs.fixedQueries.push (fixedQ opened 1) }) I,
      .countsAgree),
    ({ I with vk := { I.vk with permutation := ⟨I.vk.permutation.commitments.pop⟩ } },
      .countsAgree),
    (withDomain (fun D => { D with quotientPolyDegree := D.quotientPolyDegree + 1 }) I,
      .countsAgree),
    (advice [adviceQ 0 (2 ^ I.vk.domain.k)], .rotationsMeet),
    (advice (cs.adviceQueries.toList.take 1), .duplicateQuery),
    (withDegree (withCs (fun cs => { cs with
        lookups := #[], permutation := ⟨#[]⟩
        adviceQueries := (Array.range cs.numAdviceColumns).map fun c =>
          adviceQ c (if c = 0 then 1 else 0) })
      { I with vk := { I.vk with permutation := ⟨#[]⟩ } }), .pointSetsFixed),
    (advice ((List.range 40).map fun i => adviceQ 0 (i + 2)),
      .window .rotPoints (40 + P.rotations.length)),
    (wide, .window .x1Powers 0),
    (advice ((List.range 3).flatMap fun c => (List.range (20 + c)).map fun i => adviceQ c (i + 2)),
      .window .qEvalSet 0),
    (withCs (fun cs => { cs with numAdviceColumns := cs.numAdviceColumns + 1
                                 adviceColumnPhase := cs.adviceColumnPhase.push ⟨0⟩ }) I,
      .uncoveredPoint (.com (.advice 0 cs.numAdviceColumns))) ]

/-- The same refusal; of a window only its name counts, the test does not compute how much is
    needed. -/
def sameRefusal : PlanError → PlanError → Bool
  | .window w n, .window w' n' => w == w' && (n' == 0 || n == n')
  | .lagrangeTable _, .lagrangeTable _ => true
  | e, e' => e == e'

/-- The wrong inputs that are not refused as they should be. -/
def refusalFailures (I : GenInput) : List String :=
  (refusals I).filterMap fun (J, e) =>
    match Plan.of J ⟨0, 0, 0, 0, 0⟩ with
    | .error e' => if sameRefusal e' e then none else some s!"expected {repr e}, got {repr e'}"
    | .ok _ => some s!"expected {repr e}, but the key is accepted"

/-! ### The run -/

/-- Every v1 circuit under `root` (or those named), and the refusals. Exit code 0 when everything is
    equal and every refusal is the expected one. -/
def planMain (root : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    done := c.name :: done
    let rec ← IO.ofExcept (← Recorded.read d.path)
    let json (f : String) := do IO.ofExcept (jParse (← IO.FS.readFile (← fileOf d.path f)))
    let cert ← json "quotient_certificate.json"
    let some certHash := (jString cert "certificate_hash").toOption.bind hexNat
      | throw (IO.userError "no certificate hash")
    match planCase c rec certHash (← json "proof_evaluation_counts.json") with
    | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
    | .ok (s, l) =>
        let wrong := l.filterMap fun k => k.2.map fun e => s!"  {k.1}: {e}"
        IO.println s!"{c.name}: {if wrong.isEmpty then "EQUAL" else "FAIL"}, {l.length} \
          comparisons; {s}"
        for w in wrong do IO.println w
        unless wrong.isEmpty do bad := bad + 1
    if c.name == controlCircuit then
      let wrong := refusalFailures c.input
      IO.println s!"refusals: {(refusals c.input).length} wrong inputs made from {c.name}, \
        {if wrong.isEmpty then "each refused for its reason" else "FAIL"}"
      for w in wrong do IO.println s!"  {w}"
      unless wrong.isEmpty do bad := bad + 1
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{done.length} circuits, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus
