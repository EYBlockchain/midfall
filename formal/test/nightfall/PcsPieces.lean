import Harness
import Midfall.Gen.Names

/-!
# PcsPieces: the multi-open section

## Purpose
The multi-open section of a verifier, printed from its builder (`Midfall.Ir.OpeningSchedule`),
compared and checked: for the deployed contract the lines 2785–3018 and 3187–3411 (with the braces
of the evaluation of `f`, 3019–3022 and 3186), and the same for the other verifiers of
`corpus/pin-outputs` (`PcsCorpus.lean`). The body of the evaluation of `f` is `FEvalPieces.lean`'s.

**How the schedule is obtained.** It has 175 addresses for the deployed contract (102
evaluations, 63 commitments, the commitments of 10 selectors), so it is read from the contract's
text when the test runs (`scheduleOf`), and no list of addresses is stored here. The reader takes the addresses, the
rotations and the order of the commitments, and nothing about form: which sets are printed with a
loop, the offsets, the numbers of terms, the lengths and the names are the builder's. What the
reader could get wrong without a comparison noticing is tested apart:
* the shape of the deployed schedule against values written by hand (`nightfallShape`);
* that the final multi-scalar multiplication contains every commitment of the key and of the proof
  exactly once, and that every evaluation of the proof is batched exactly once (`coversOnce`);
* that every Solidity constant the section prints by name has, in the contract, the value the
  builder gives it (`namesOk`); the comparison of the text cannot see a wrong value behind a name.

**What is not shown here**: that the contract pairs each commitment with its own evaluations. Were
two commitments exchanged in the contract, the reader would put them exchanged into the schedule and
every line would agree. That is a property of the schedule, to be shown when it is computed from the
constraint system instead of read from the text.

## Main definitions
* `scheduleOf`: the schedule, from a verifier's text. `pcsStart`: where the section starts.
* `sectionPieces`: the section printed once and cut into its sub-blocks, for the comparison.
* `coversOnce`, `namesOk`: the two tests above.
* `pcsPieces`, `pcsChecks`: the comparisons and the check runs of the deployed contract.
* `sectionChecks`, `pcsControls`: the check runs of a schedule (each sub-block alone, then all in
  one run), and those that must be rejected.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. The one run of all sub-blocks has a stand-in for the evaluation of `f`
(`fEvalStub`), with the same reads and the same write; it assumes nothing about the words that the
sub-blocks write for each other (`openingStart`).

## References
`test/nightfall/README.md`; `Midfall/Ir/Blocks/Opening/*.lean`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen Midfall.QvmTest

/-! ### Reading a schedule from a verifier's text -/

/-- The line (from 0) after which the section starts: the line before "PCS computation", its
    banner's rule. -/
def pcsStart (ls : Array String) : Except String Nat :=
  match ls.findIdx? fun l => (l.splitOn "PCS computation (multi-prepare").length = 2 with
  | some i => .ok (i - 1)
  | none => .error "no PCS section"

/-- The lines of the sub-blocks, each without its comment, its braces and its indentation: cut at
    the first comment line of each, up to the brace that closes the section. -/
def subBlocks (ls : Array String) : Except String (List (List String)) := do
  let a ← pcsStart ls
  let sec := ((ls.extract a ls.size).toList.takeWhile (· ≠ "            }")).map
    (·.trimAscii.toString)
  let step : List (List String) → String → List (List String) := fun bs l =>
    if l.startsWith "// Generated PCS sub-block" then [] :: bs
    else match bs with
      | b :: bs => (l :: b) :: bs
      | [] => []
  return (sec.foldl step []).reverse.map fun b => (b.reverse.drop 3).dropLast

/-- The number after a prefix (`numAfter "x4_pow_" "x4_pow_3" = some 3`). -/
def numAfter (p s : String) : Option Nat :=
  if s.startsWith p then (s.drop p.length).toNat? else none

/-- A word of the window `w`: the tokens of `add(w, off)`, as a word index. -/
def winTok (w : String) : List String → Option Nat
  | ["add", "(", x, ",", o, ")"] => if x = w then (· / 32) <$> number o else none
  | _ => none

/-- The tokens inside `f( … )`. -/
def inside (f : String) : List String → Option (List String)
  | g :: "(" :: ts => if g = f ∧ ts.getLast? = some ")" then some ts.dropLast else none
  | _ => none

/-- An evaluation's address. -/
def evalTok : List String → Option EvalRef
  | ["QUOTIENT_EVAL_MPTR"] => some .linearization
  | [x] => .proof <$> number x
  | _ => none

/-- **The rotation points**: the walk of sub-block 1, replayed; the rotation stored at each word. -/
def readRots (b : List String) : Except String (List (Nat × Int)) := do
  let (_, out) ← b.foldlM (init := ((0 : Int), ([] : List (Nat × Int)))) fun (cur, out) l =>
    match tokens l with
    | [] | "let" :: "x" :: _ | "let" :: "omega" :: _ | "let" :: "omega_inv" :: _ => .ok (cur, out)
    | ["let", "x_pow_of_omega", ":=", "x"] | ["x_pow_of_omega", ":=", "x"] => .ok (0, out)
    | ["x_pow_of_omega", ":=", "mulmod", "(", "x_pow_of_omega", ",", w, ",", "r", ")"] =>
        if w = "omega" then .ok (cur + 1, out)
        else if w = "omega_inv" then .ok (cur - 1, out) else .error s!"rotations: {l}"
    | "mstore" :: "(" :: rest =>
        match winTok "ROT_POINTS_MPTR" (rest.take 6), rest.drop 6 with
        | some k, [",", "x_pow_of_omega", ")"] => .ok (cur, out ++ [(k, cur)])
        | _, _ => .error s!"rotations: {l}"
    | _ => .error s!"rotations: {l}"
  return out

/-- **The evaluations of a set**, commitment after commitment, and the number of rotations. In the
    loop form they are the values stored in the table; otherwise the first commitment's are in the
    `let`s and the others in the sums. -/
def readEvals (b : List String) : Except String (List (List EvalRef)) := do
  let some m := b.head?.bind fun l => match l.splitOn " " with
      | ["//", _, m, "commitment(s)"]
      | ["//", _, m, "commitment(s)", "(rolled,", "m>=4)"] => m.toNat?
      | _ => none
    | .error s!"set comment: {b.head?}"
  let ts := b.map tokens
  let firsts := ts.filterMap fun
    | "let" :: x :: ":=" :: e => if x.startsWith "q_eval_set_" then
        (inside "mload" e).bind evalTok else none
    | _ => none
  let table := ts.filterMap fun
    | ["mstore", "(", a, ",", e, ")"] => (number a).bind fun _ => evalTok [e]
    | _ => none
  let sums := ts.filterMap fun
    | q :: ":=" :: "addmod" :: "(" :: q' :: "," ::
        "mulmod" :: "(" :: "mload" :: "(" :: x :: ")" :: _ =>
        if q = q' then evalTok [x] else none
    | _ => none
  let all := if table.isEmpty then firsts ++ sums else table
  let n := firsts.length
  unless n ≠ 0 ∧ all.length = n * m ∧ all.take n = firsts do
    .error s!"{all.length} evaluations for {m} commitments at {n} rotations"
  return (List.range m).map fun i => (all.drop (i * n)).take n

/-- **The rotations of each set**, as word indices of the rotation points: the comment line of each
    set in the evaluation of `f`, then its `dx` lines. In the order of the sets. -/
def readSetRots (b : List String) : Except String (List (List Nat)) := do
  let out ← b.foldlM (init := ([] : List (List Nat))) fun out l =>
    if l.startsWith "// --- set " then .ok ([] :: out) else
    match tokens l, out with
    | ["let", x, ":=", "addmod", "(", "x3", ",", "sub", "(", "r", ",", p, ")", ",", "r", ")"],
        o :: os =>
        match numAfter "rot_pt_" p with
        | some k => if x.startsWith "dx" then .ok ((o ++ [k]) :: os) else .error l
        | none => .error l
    | _, _ => .ok out
  return out

/-- A scalar of the multi-scalar multiplication, as the set and the position it belongs to: `1`,
    `x1^i`, `x4^s`, or the product of the last two. -/
def scalarTok (ts : List String) : Option (Nat × Nat) :=
  let x1p := fun ts => (inside "mload" ts).bind (winTok "X1_POWERS_MPTR")
  match ts with
  | ["1"] => some (0, 0)
  | [x] => (·, 0) <$> numAfter "x4_pow_" x
  | "mulmod" :: "(" :: rest => do
      let i ← x1p (rest.take 9)
      match rest.drop 9 with
      | [",", y, ",", "r", ")"] => return (← numAfter "x4_pow_" y, i)
      | _ => none
  | _ => (0, ·) <$> x1p ts

/-- What the reader of the multi-scalar multiplication collects. -/
structure MsmRead where
  /-- The address tokens of the last point copied. -/
  src : List String := []
  /-- The commitments, by set and position. -/
  coms : List ((Nat × Nat) × ComRef) := []
  /-- The number of limbs. -/
  limbs : Nat := 0
  /-- The selectors' commitments. -/
  sels : List Nat := []

/-- **The commitments**, from the pairs of the multi-scalar multiplication: a pair whose scalar is
    a product of powers is a commitment; the `let lin_query_scalar` line gives the place of the
    linearized one; the pairs with the current limb's scalar are limbs, those with a bucket are
    selectors. Lines before the pairs are not looked at. -/
def readMsm (b : List String) : Except String MsmRead :=
  b.foldlM (init := {}) fun st l =>
    match tokens l with
    | "mcopy" :: "(" :: _ :: "," :: rest => .ok { st with src := rest.dropLast.dropLast.dropLast }
    | "let" :: x :: ":=" :: e =>
        if x.startsWith "lin_query_scalar_" then
          match scalarTok e with
          | some p => .ok { st with coms := st.coms ++ [(p, .linearization)] }
          | none => .error s!"scalar: {l}"
        else .ok st
    | "mstore" :: "(" :: _ :: "," :: rest =>
        let e := rest.dropLast
        match st.src, scalarTok e, e with
        | _, _, ["v"] | ["F_COM_MPTR"], _, _ => .ok st
        | [a], some p, _ => match number a with
          | some a => .ok { st with coms := st.coms ++ [(p, .point a)] }
          | none => .error s!"point: {l}"
        | "add" :: "(" :: "QUOTIENT_LIMB_COMMS_MPTR_BASE" :: _, none, _ =>
            .ok { st with limbs := st.limbs + 1 }
        | [a], none, "mulmod" :: "(" :: q :: _ =>
          match number a, q.startsWith "lin_query_scalar_" with
          | some a, true => .ok { st with sels := st.sels ++ [a] }
          | _, _ => .error s!"selector: {l}"
        | _, _, _ => .error s!"pair: {l}"
    | _ => .ok st

/-- The value of a constant of the contract. -/
def constOf (cs : List (String × Nat)) (n : String) : Except String Nat :=
  match cs.lookup n with
  | some v => .ok v
  | none => .error s!"no constant {n}"

/-- **The schedule of a verifier**, from its text. A commitment missing from the multi-scalar
    multiplication is the identity. -/
def scheduleOf (src : String) (ls : Array String) : Except String OpeningSchedule := do
  let cs := constants (tokens src)
  let bs ← subBlocks ls
  let n := bs.length - 5
  let rots ← readRots (bs.getD 0 [])
  let evals ← (bs.drop 2).take n |>.mapM readEvals
  let setRots ← readSetRots (bs.getD (n + 2) [])
  let msm ← readMsm (bs.getD (n + 3) [])
  let rotOf := fun k => match rots.lookup k with
    | some r => .ok r
    | none => .error s!"rot_pt_{k} was never stored"
  let sets ← (evals.zip setRots).zipIdx.mapM fun ((es, ks), s) => do
    return { rots := ← ks.mapM rotOf
             coms := es.zipIdx.map fun (e, i) => ⟨(msm.coms.lookup (s, i)).getD .identity, e⟩ }
  unless sets.length = n ∧ setRots.length = n do .error s!"{setRots.length} sets for {n} sub-blocks"
  unless msm.coms.all fun p => decide (p.1.1 < n ∧ p.1.2 < ((evals.getD p.1.1 []).length)) do
    .error "a pair of no commitment"
  return { sets, numQuotients := msm.limbs, selectorComs := msm.sels
           truncated := (bs.getD (n + 3) []).contains "let x4_pow_full := 1"
           lowMptr := ← constOf cs "TRANSCRIPT_MPTR", vkMptr := ← constOf cs "VK_MPTR"
           challengeMptr := ← constOf cs "CHALLENGE_MPTR", thetaMptr := ← constOf cs "THETA_MPTR"
           limbMptr := ← constOf cs "QUOTIENT_LIMB_COMMS_MPTR_BASE"
           selMptr := ← constOf cs "SELECTOR_ACC_MPTR" }

/-! ### Tests of the reading that the comparison does not make -/

/-- **Every constant the section names has the contract's value**: the names whose value differs or
    that the contract does not declare, with the number of names looked at. -/
def namesOk (src : String) (c : PCode) : Except String Nat := do
  let cs := constants (tokens src)
  let used := (namesL c.toCst).eraseDups
  match used.filter fun p => cs.lookup p.1 ≠ some p.2 with
  | [] => .ok used.length
  | bad => .error s!"constants with another value in the contract: {bad}"

/-- **Every evaluation of the proof is batched once, and every commitment of the key and of the
    proof is in the multi-scalar multiplication once.** The evaluations are the words from
    `REVERSED_EVALS_MPTR` to the proof's first commitment; the commitments, the points from there
    to the selector buckets, and those of the key, which end with the payload: the `nk` last points
    of the payload, `nk` being what remains of the count (the test then says that they are
    consecutive and end where the payload ends).

    The identity, which the reader infers from a gap, must be the commitment whose evaluation is the
    first of the proof: that of the committed instance (`EvalRead::CommittedInstance`,
    `encoding/mod.rs:436-439`). -/
def coversOnce (src : String) (S : OpeningSchedule) : Except String String := do
  let cs := constants (tokens src)
  let e0 ← constOf cs "REVERSED_EVALS_MPTR"
  let c0 ← constOf cs "ADVICE_COMMS_MPTR_BASE"
  let evals := (S.sets.flatMap OpeningSet.refs).filterMap fun
    | .proof a => some a
    | .linearization => none
  unless evals.mergeSort = (List.range ((c0 - e0) / 32)).map (e0 + 32 * ·) do
    .error s!"the {evals.length} evaluations are not the {(c0 - e0) / 32} of the proof, each once"
  let points := (S.entries.filterMap fun
      | (_, _, .point a) => some a
      | _ => none) ++ S.selectorComs ++
    (List.range S.numQuotients).map (S.limbMptr + 128 * ·)
  let np := (S.selMptr - c0) / 128
  let nk := points.length - np
  unless points.mergeSort = (List.range nk).map (S.challengeMptr - 128 * nk + 128 * ·) ++
      (List.range np).map (c0 + 128 * ·) do
    .error "the points are not those of the key and of the proof, each once"
  unless points.length + 1 = S.msmTerms do .error "the number of terms"
  unless S.sets.all fun P => P.coms.all fun c =>
      decide (c.com ≠ .identity) || c.evals.contains (.proof e0) do
    .error "the identity is not where the committed instance is evaluated"
  return s!"{evals.length} evaluations and {nk} + {np} commitments, each once"

/-! ### The comparisons -/

/-- The section without the body of the evaluation of `f`. -/
def sectionOf (S : OpeningSchedule) : PCode := S.openingPC 0 0 []

/-- **The section, printed once and cut into its sub-blocks**; `a` is its first line. The body of
    the evaluation of `f`, `skip` lines, is left out; every other line is in one piece, the last
    piece takes whatever is printed after it. -/
def sectionPieces (S : OpeningSchedule) (a skip : Nat) : List Piece :=
  let n := S.sets.length
  let ls := linesL 12 (sectionOf S).toCst
  -- the lines from which each sub-block starts, in the printed section
  let starts := (ls.zipIdx.filter fun (l, _) =>
    l.startsWith "                // Generated PCS sub-block").map (·.2)
  let mk := fun (tag : String) (i j off : Nat) =>
    ({ tag, first := a + off + i, last := a + off + j - 1,
       text := "\n".intercalate ((ls.drop i).take (j - i)), ofKey := false } : Piece)
  let at' := fun k => starts.getD k ls.length
  mk "banner" 0 (at' 0) 0 ::
  ((List.range (n + 2)).map fun k => mk s!"sub-block {k + 1}" (at' k) (at' (k + 1)) 0) ++
  [mk s!"sub-block {n + 3}, without its body" (at' (n + 2)) (at' (n + 2) + 4) 0,
   mk s!"sub-block {n + 3}, its end" (at' (n + 2) + 4) (at' (n + 3)) skip,
   mk s!"sub-block {n + 4}" (at' (n + 3)) (at' (n + 4)) skip,
   mk s!"sub-block {n + 5} and the end" (at' (n + 4)) ls.length skip]

/-- **The shape of the deployed schedule, by hand**: for each set, its rotations (V l.3180,
    3151–3152, 3122–3123, 3078–3080, 3034–3036, the words of the walk of l.2804–2820) and its number
    of commitments (l.2841, 2901, 2915, 2929, 2985); 4 limbs (l.3298–3307), 10 selectors
    (l.3310–3328), truncated powers (l.3197), 78 terms (l.3192). -/
def nightfallShape : List (List Int × Nat) × Nat × Nat × Bool × Nat :=
  ([([0], 43), ([0, -1], 3), ([0, 1], 3), ([0, 1, -1], 11), ([0, 1, -10], 5)], 4, 10, true, 78)

/-- The shape of a schedule. -/
def shapeOf (S : OpeningSchedule) : List (List Int × Nat) × Nat × Nat × Bool × Nat :=
  (S.sets.map fun P => (P.rots, P.coms.length), S.numQuotients, S.selectorComs.length, S.truncated,
    S.msmTerms)

/-- The deployed schedule, with every test on it. -/
def nightfallSchedule (d : Deployed) : Except String OpeningSchedule := do
  let S ← scheduleOf d.src d.srcLines
  unless shapeOf S = nightfallShape do .error s!"the schedule's shape: {repr (shapeOf S)}"
  unless (S.lowMptr, S.vkMptr, S.challengeMptr, S.selMptr, S.scratch) =
    (0x80, vkMptr, challengeMptr, selMptr, numerMptr) do .error "the addresses of the harness"
  unless S.wf do .error "the schedule is not well-formed"
  let _ ← namesOk d.src (sectionOf S)
  let _ ← coversOnce d.src S
  return S

/-- The comparisons of this part. The body of the evaluation of `f` is lines 3023–3185. -/
def pcsPieces (d : Deployed) : Except String (List Piece) := do
  return sectionPieces (← nightfallSchedule d) 2785 (3185 + 1 - 3023)

/-! ### The check runs -/

/-- **The start state of a sub-block checked alone**, for the memory map `m`: that of a segment
    (`segStart`, whose map is the deployed one), and the selector buckets, which the quotient's
    block wrote. -/
def startOf (m : MainMap) (L : Layout) : SState :=
  { segStart with
    D := ((DSet.all.kill m.low m.vk).kill m.sel m.top).write L "sel" 0 m.nsel }

/-- **The start state of the one run**: as `startOf`, without the words that the section writes and
    then reads (the rotation points, the powers of `x1`, the batched evaluations, `f(x3)`, `v`).
    What is left of `data` is what earlier blocks write, and the words of `FINAL_COM_MPTR`: the
    check asks that a call's output words are meaningful before the call. -/
def openingStart (S : OpeningSchedule) (m : MainMap) (L : Layout) : SState :=
  let s := startOf m L
  let gone : List (OpeningWord × Nat) := [(.rotPoints, S.distinctRots.length),
    (.x1Powers, S.x1Count), (.qEvalSet, S.evalOff S.sets.length), (.fEval, 1), (.v, 1)]
  { s with D := gone.foldl (fun D p => D.kill (S.at' p.1) (S.at' p.1 + 32 * p.2)) s.D }

/-- **A stand-in for the evaluation of `f`** in the one run: it reads every rotation point and every
    batched evaluation, as the real block does, and writes the word at `F_EVAL_MPTR`. It makes no
    call. -/
def fEvalStub (S : OpeningSchedule) : List PCode :=
  (List.range S.distinctRots.length).map (fun k => .pop (S.winLd .rotPoints k)) ++
  (List.range (S.evalOff S.sets.length)).map (fun k => .pop (S.winLd .qEvalSet k)) ++
  [.store (S.adr .fEval) "data" (S.ix .fEval) (pd 0)]

/-- **The check runs of a schedule** in the layout `L` of the map `m`: each sub-block alone, then
    the whole section in one run, with `fEvalStub` for the evaluation of `f`. -/
def sectionChecks (S : OpeningSchedule) (m : MainMap) (L : Layout) : List CheckRun :=
  let n := S.sets.length
  let sub := fun (k : Nat) (body : List PCode) =>
    ({ tag := s!"sub-block {k} alone", fns := [], start := startOf m L, tabs := S.tabs,
       code := [subBlockPC k body] } : CheckRun)
  let bodies := (S.openingBodies 0 0 []).zipIdx.filter fun p => p.2 ≠ n + 2 ∧ p.2 ≠ n + 4
  (bodies.map fun (b, i) => sub (i + 1) b) ++
  [sub (n + 5) (S.pairingInputsPC 0),
   { tag := s!"the section in one run, with a stand-in for sub-block {n + 3}", fns := [],
     start := openingStart S m L, tabs := S.tabs, code := [S.openingPC 0 0 (fEvalStub S)] }]

/-- Entry `j` of the table of set `s`, changed by `f`. -/
def changeTab (f : Nat → Nat) (s j : Nat) (tabs : List (RegionName × List Nat)) :
    List (RegionName × List Nat) :=
  tabs.map fun t => if t.1 = evalTab s then (t.1, t.2.modify j f) else t

/-- **The controls**, all rejected:
    * the table of set 3 has a wrong address at entry 4 (commitment 1, rotation 1) while the code
      stores the right one;
    * the code stores that wrong address too, so the loop would read another evaluation than its
      annotation says;
    * the frame of the multi-scalar multiplication starts one pair lower, on the last five selector
      buckets, which it still reads. Its words are named in the region `inv`, which starts at the
      buckets, so that the addresses are right and only the overlap is wrong;
    * the one run without sub-block 2: the powers of `x1` are then never written. -/
def pcsControls (S : OpeningSchedule) (m : MainMap) (L : Layout) : List CheckRun :=
  let start := startOf m L
  let wrong := changeTab (· + 32) 3 4 S.tabs
  let P := S.sets.getD 3 ⟨[], []⟩
  let set3 := S.evalSetPC 3 P
  let badStore : List PCode := set3.zipIdx.map fun (c, j) =>
    if j = 4 then match c with
      | .store a r i _ => .store a r i (ph ((S.tab P).getD 4 0 + 32))
      | c => c
    else c
  let lower : MsmFrame := ⟨"inv", S.selectorComs.length - 5, S.scratch - 160⟩
  let run := fun tag start tabs code => ({ tag, fns := [], start, tabs, code, accept := false } :
    CheckRun)
  [run "sub-block 6, a wrong address in the table" start wrong [subBlockPC 6 set3],
   run "sub-block 6, a wrong address in the table and in the code" start wrong
     [subBlockPC 6 badStore],
   run "sub-block 9, its frame one pair lower" start S.tabs [subBlockPC 9 (S.finalMsmPC 0 lower)],
   run "the one run without sub-block 2" (openingStart S m L) S.tabs
     (((S.openingBodies 0 0 (fEvalStub S)).eraseIdx 1).map .block)]

/-- The check runs of this part. -/
def pcsChecks (d : Deployed) : Except String (List CheckRun) := do
  let S ← nightfallSchedule d
  let L := nightfallLayout d S.tabs
  return sectionChecks S nightfallMap L ++ pcsControls S nightfallMap L

end Midfall.Nightfall
