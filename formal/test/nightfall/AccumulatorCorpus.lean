import AccumulatorPieces
import LagrangePieces

/-!
# AccumulatorCorpus: the Lagrange and accumulator parts of the other verifiers

## Purpose
Prints, compares and checks the pieces of the parts `lagrange` and `accumulator` for other outputs
of the pinned Rust generator (`corpus/pin-outputs`), with the builders the deployed contract is
compared with. It shows the branches the deployed contract does not take: the point-and-scalar
encoding, with and without a tail of fixed-base scalars, a contract without an accumulator, and an
accumulator scratch far above the scratch of `batch_invert`.

    lake build midfall-accumulator-corpus
    .lake/build/bin/midfall-accumulator-corpus corpus/pin-outputs/*/Halo2Verifier.sol

Each argument is a verifier. An output with trace or gas-checkpoint lines is reported and not
compared: the builders exclude those options.

## Main definitions
* `after?`, `num`, `numAfter`: reading a number that follows a given text.
* `Plans`, `plansOf`: the three plans of a verifier, and its memory map, read off its text.
* `runFile`, `main`: one verifier; the run. Exit code 0 when every comparison is equal and every
  check says what it must: accepted, but refused with a tail
  (`Midfall.Ir.Blocks.Accumulator`, "Two limits of the check").

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The plans are read off the text they are then compared with. So a wrong number in the generator is
not found here, only a wrong text around it; the comparison is over all the lines of a piece, and
the check compares the addresses with the memory map. A check starts as after the key's load, with
every slot meaningful; the key's words are 0, since the code only copies them.

No output of the corpus has 0 public inputs: that branch of the Lagrange block is compared with
nothing.

## References
`corpus/pin-outputs/MANIFEST.md`; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen

/-! ### Reading -/

/-- The text between the first `pat` and the next `stop`. -/
def after? (src pat stop : String) : Option String :=
  match src.splitOn pat with
  | _ :: x :: _ => (x.splitOn stop).head?
  | _ => none

/-- A number as the contracts write it: decimal, or hexadecimal after `0x`. -/
def num (s : String) : Except String Nat := do
  let (b, cs) := match s.trimAscii.toString.toList with
    | '0' :: 'x' :: cs => (16, cs)
    | cs => (10, cs)
  if cs.isEmpty then throw s!"no number: {s}"
  cs.foldlM (fun n c =>
    let v := if c.isDigit then c.toNat - 48 else c.toNat - 87
    if c.isDigit || (b = 16 && 'a' ≤ c && c ≤ 'f') then .ok (b * n + v)
    else .error s!"no number: {s}") 0

/-- The number between the first `pat` and the next `stop`. -/
def numAfter (src pat stop : String) : Except String Nat := do
  match after? src pat stop with
  | some s => num s
  | none => throw s!"not found: {pat}"

/-- What the pieces of these parts are generated from, for one verifier. -/
structure Plans where
  /-- The accumulator's plan, if there is an accumulator. -/
  acc : Option AccPlan
  /-- The final pairing's plan. -/
  pairing : PairingPlan
  /-- The Lagrange block's plan. -/
  lagrange : LagrangePlan
  /-- The memory map. The interpreter's regions do not matter here: they have no size. -/
  map : MainMap

/-- The bases of the tail, in order: the address in the comment before each scalar, and whether the
    comment on negation follows. -/
def tailOf (src : String) : Except String (List (Nat × Bool)) :=
  let parts := src.splitOn "corresponding base point is embedded in verifier memory at\n"
  (parts.drop 1).mapM fun x => do
      let code := (x.splitOn "if fixed_scalar_").headD ""
      return (← numAfter x "// " ".", decide ((code.splitOn "negated scalar").length > 1))

/-- The plans and the memory map, from the constants and the literals of the text. -/
def plansOf (src : String) : Except String Plans := do
  let const (c : String) := numAfter src s!" {c} = " ";"
  let vkA ← const "VK_MPTR"
  let challenge ← const "CHALLENGE_MPTR"
  let theta ← const "THETA_MPTR"
  let instanceC ← const "INSTANCE_CPTR"
  let sel ← const "BATCH_INV_SCRATCH_MPTR"
  let acc ←
    if (after? src "function validate_public_accumulator(" "{").isNone then pure none else do
      let pair := (after? src "function load_acc_point(" "{").all fun h =>
        (h.splitOn "is_id").length = 1
      pure <| some {
        kind := if pair then .pointPair else .pointAndScalar
        offset := (← numAfter src "acc_instance_ptr := add(INSTANCE_CPTR, " ")") / 32
        limbs := ← numAfter src "let n := " "\n"
        limbBits := ← numAfter src "let bits := " "\n"
        fixedBases := ← tailOf src
        scratchPtr := ← numAfter src "let acc_scratch := " "\n"
        invMptr := sel, instanceCptr := instanceC, vkMptr := vkA
        challengeMptr := challenge, thetaMptr := theta }
  return {
    acc
    pairing := { nightfallPairing with
      vkMptr := vkA, challengeMptr := challenge, thetaMptr := theta }
    lagrange := {
      k := ← numAfter src "let k := " "\n"
      numInstances := (← numAfter src "let instance_cptr_end := add(instance_cptr, " ")") / 32
      numNegLagranges := (← numAfter src "let l_i_cptr_end := add(X_N_MPTR, " ")") / 32
      vkMptr := vkA, challengeMptr := challenge, thetaMptr := theta
      instanceCptr := instanceC, batchInvMptr := sel }
    map := { low := ← const "TRANSCRIPT_MPTR", frame := vkA - 0x100, vk := vkA
             dataBase := challenge, sel, nsel := 0, numer := sel, spow := sel, npow := 0
             stack := sel, top := ← const "TRACE_U256_MPTR" } }

/-! ### One verifier -/

/-- The layout of the memory map `m`, with a key of zeros; an error if a region is out of range. -/
def corpusLayout (m : MainMap) : Except String Layout :=
  if h : (m.table.all fun p => decide (p.2.base + 32 * p.2.words < 2 ^ 32)) = true then
    .ok (Layout.ofRegions m.table (some ⟨.vk, "vk", Array.replicate (m.dataBase - m.vk) 0⟩) h [])
  else .error "a region is out of range"

/-- The number of the first line for which `p` holds. -/
def lineOf (d : Deployed) (p : String → Bool) : Except String Nat :=
  match d.srcLines.findIdx? p with
  | some i => .ok (i + 1)
  | none => .error "a line is missing"

/-- One verifier: whether all is well, and the report; `none` for an output that is not compared. -/
def runFile (src : String) : Except String (Option (Bool × List String)) := do
  if (src.splitOn "function trace_u256(").length > 1 ||
      (src.splitOn "function gas_checkpoint(").length > 1 then
    return none
  let d : Deployed :=
    { src, key := "", srcLines := (src.splitOn "\n").toArray, keyLines := #[], pay := #[] }
  let P ← plansOf src
  let L := lagrangePC P.lagrange 0
  let F := finalPairingPC P.pairing P.acc.isSome 0
  let last (a : Nat) (cs : List Cst) : Nat := a + ((printL 12 cs).splitOn "\n").length - 1
  let has (s l : String) : Bool := (l.splitOn s).length > 1
  -- where each group of pieces starts
  let bi := (batchInvertPF (P.lagrange.batchAt 0)).toCst
  let b0 ← lineOf d (has "EC primitives (EIP-2537 wrappers)")
  let e0 := last b0 bi + 1
  let ec := (ecPairingPF P.pairing 0 0 0).toCst
  let helpers := accHelperPieces P.acc (last e0 ec + 1)
  let r0 := (helpers.getLast?.map (·.last)).getD 0 + 1
  let l0 := (← lineOf d (has "// Lagrange & instance-evaluation block")) - 2
  let f0 := (← lineOf d (has "// Batch the prevalidated public IVC")) - 1
  let pieces :=
    [piece "batch_invert" b0 (last b0 bi) 12 bi, piece "ec_pairing" e0 (last e0 ec) 12 ec] ++
    helpers ++
    [piece "r and success" r0 (r0 + 4) 12 (toCstL rAndSuccessPC),
     piece "gap before the key section" (r0 + 5) (r0 + 7) 12 (keyGap.map .trivia),
     piece "Lagrange block" l0 (last l0 (toCstL L)) 12 (toCstL L)] ++
    finalPairingPieces P.pairing P.acc.isSome f0 (last f0 (toCstL F))
  let bad := (pieces.map (·.run d)).filter (!·.1)
  let lay ← corpusLayout P.map
  let check (tag : String) (fns : Fns) (code : List PCode) (accept : Bool) : Bool × String :=
    match checkL ⟨lay, fns⟩ none { segStart with D := DSet.all } 0 (toACodeL code) with
    | .ok _ => (accept, s!"{tag}: accepted")
    | .error e => (!accept, s!"{tag}: REJECTED: {(repr e).pretty}")
  let checks :=
    [check "Lagrange block" lagrangeFns L true,
     check "final pairing" [(ecPairingPF P.pairing 0 0 0).sig] (F ++ finalPC P.map.low) true] ++
    (match P.acc with
      | none => []
      | some A => [check "early check" ((accHelpersPF (some A)).map PFn.sig)
          (accPrecheckPC (accValidateI A 0)) A.tail.isEmpty])
  let what := match P.acc with
    | none => "no accumulator"
    | some A => s!"{if A.kind = AccKind.pointPair then "point pair" else "point and scalar"}, \
        offset {A.offset}, tail {A.tail.length}, scratch word {A.scratchIx} of inv"
  return some (bad.isEmpty && checks.all (·.1),
    s!"{what}; k {P.lagrange.k}, {P.lagrange.numInstances} inputs, {P.lagrange.numNegLagranges} \
      rotations; {pieces.length - bad.length} of {pieces.length} pieces equal" ::
    bad.map (·.2) ++ checks.map fun c => c.2 ++ (if c.1 then "" else " FAIL"))

end Midfall.Nightfall

open Midfall.Nightfall in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  if args.isEmpty then IO.eprintln "usage: midfall-accumulator-corpus <verifier .sol> …"; return 2
  let mut good := 0
  let mut skipped := 0
  for f in args do
    let name := "/".intercalate (((f.splitOn "/").dropLast.reverse.take 2).reverse)
    match runFile (← IO.FS.readFile f) with
    | .error e => IO.println s!"{name}: FAILED: {e}"
    | .ok none =>
        IO.println s!"{name}: trace or gas-checkpoint lines: not compared"
        skipped := skipped + 1
    | .ok (some (ok, ls)) =>
        IO.println s!"{name}: {"\n    ".intercalate ls}{if ok then "" else "\n    FAIL"}"
        if ok then good := good + 1
  IO.println s!"{good} of {args.length - skipped} compared verifiers as expected; {skipped} not \
    compared"
  return if good + skipped = args.length && good > 0 then 0 else 1
