import Conformance.Bundle
import OpeningWords
import Midfall.Spec.Precompiles

/-!
# StageOpeningTrace: the opening section on a recorded proof, with real points

## Purpose
Runs the code of the opening section (`openingC`) on the values of a proof that the Rust prover
made, with the models of the precompiles in `Midfall/Spec/Externals.lean` on the real curve, and
compares with the recorded trace of the deployed verifier and with the points of Rust's `DualMSM`.

    lake env lean --run test/corpus/StageOpeningTrace.lean corpus/pin-outputs/poseidon \
      corpus/conformance/poseidon-testsrs

It needs the compiled `OpeningWords`.

## Main definitions
* `msmKats`: `g1MsmOutput` on more than one pair, the fact of task W6m (`g1MsmOutput_pairs`), and on
  none.
* `honest`: the precompiles that `HonestPrecompiles` describes. The pairing is not used here.
* `traceChecks`: the comparisons.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The typed points `finalComT`, `pairT`: they need the group laws of the curve as a Lean instance,
which the library does not have. `StageOpeningCode.lean` compares them with the code over the toy
group; here the code is compared with Rust.

## References
docs/STAGES.md §6, group W6; `corpus/conformance/README.md`.
-/

set_option autoImplicit false

namespace Midfall.Corpus.OpeningTrace

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Lowering Midfall.Reference
open Midfall.Conformance Midfall.Corpus.OpeningCode Midfall.Proofs.Algebra.Stages
open Midfall.Ir (Precompiles Oracle Res Store semL)
open Midfall.Gen (Plan)

/-- A named check. -/
abbrev Check := String × Bool

/-- A real point. -/
abbrev Pt := Instances.G1Affine

/-- The point at infinity. -/
local instance : One Pt := ⟨⟨true, 0, 0⟩⟩

/-- Multiplications of more than one pair, on real points. -/
def msmKats : List Check :=
  let w := Midfall.Yul.bytesOfWords
  let g := w Midfall.Yul.katG1GenWords
  let d := w Midfall.Yul.katG1DoubleWords
  let m := w Midfall.Yul.katG1NegWords
  let o := Midfall.Yul.bytesZero 128
  let out (ps : List (Bytes × Nat)) := Midfall.Yul.g1MsmOutput (Midfall.Yul.g1MsmFrame
    (ps.map fun (P, s) => (P, Midfall.Yul.bytesOfWords [s])))
  [("1·G + 1·G = 2·G", out [(g, 1), (g, 1)] == some d),
   ("2·G + 5·O + 0·G = 2·G", out [(g, 2), (o, 5), (g, 0)] == some d),
   ("1·G + 1·(-G) = O", out [(g, 1), (m, 1)] == some o),
   ("3·G + 1·(-G) + 0·O = 2·G", out [(g, 3), (m, 1), (o, 0)] == some d),
   ("only the point at infinity", out [(o, 7), (o, 0)] == some o),
   ("no pair: the precompile fails", out [] == none)]

/-- The honest precompiles, with a pairing that is never asked. -/
def honest : Precompiles := fun ad inp =>
  ((Midfall.Yul.honestRelations fun _ => false).find? (·.address == ad)).bind fun rel =>
    (rel.respond ⟨.staticcall, 0, ad, 0, ⟨inp.toArray⟩⟩).map (·.returndata.data.toList)

/-- The messages of proof bytes with the given kinds. -/
def messagesOf : List WireSlot → Bytes → Nat → Option (List (Msg (Fr r) Pt))
  | [], b, i => if i = b.size then some [] else none
  | .g1 :: K, b, i => do
      let P ← Instances.g1AffineCodec.ofCompressed? (← bytesTake b i 48)
      return .g1 P :: (← messagesOf K b (i + 48))
  | .fr :: K, b, i => do
      let a ← frOfRepr? (← bytesTake b i 32)
      return .fr a :: (← messagesOf K b (i + 32))

/-- **The comparisons.** The typed input is made from the proof, and from the challenges, the
    selectors' folds and `x^n` of the trace. -/
def traceChecks (p : Plan) (trace : JValue) (proof : Bytes) : Except String (List Check) := do
  let c := Instances.g1AffineCodec
  let entries ← (← jArray trace "solidity_trace").mapM fun e => do
    return ((← jString e "name"), (← jHexBytes' (← jString e "data_hex")))
  let all (n : String) : List Bytes := (entries.filter (·.1 == n)).toList.map (·.2)
  let bytes (n : String) : Except String Bytes := match all n with
    | [b] => .ok b
    | l => .error s!"{l.length} entries {n}"
  let toFr (b : Bytes) : Fr r := ((bytesToNatBE b : ℕ) : Fr r)
  let fr (n : String) : Except String (Fr r) := return toFr (← bytes n)
  let raw := p.input.vk
  let some fixed := raw.fixedCommitments.toList.mapM c.ofEip? | .error "fixed commitments"
  let some perm := raw.permutation.commitments.toList.mapM c.ofEip? | .error "permutation"
  let vk : VerifyingKey (Fr r) Pt :=
    { domain := raw.domain, fixedCommitments := fixed.toArray, permutation := ⟨perm.toArray⟩
      cs := raw.cs, csDegree := raw.csDegree, transcriptRepr := raw.transcriptRepr }
  let some ms := messagesOf (schedule raw (Features.of p.input.render)) proof 0 | .error "messages"
  let some g := c.ofEip? (Midfall.Yul.bytesOfWords Midfall.Yul.katG1GenWords) | .error "generator"
  let frs := ms.filterMap fun | .fr z => some z | .g1 _ => none
  let n := p.protocol.evals.length
  let x ← fr "x"
  let xn ← fr "x_n"
  let rd : Reads (Fr r) Pt :=
    { pts := ms.filterMap fun | .g1 P => some P | .fr _ => none
      evals := frs.take n, qEvals := frs.drop n, user := []
      theta := ← fr "theta", beta := ← fr "beta", gamma := ← fr "gamma", trash := ← fr "trash_challenge"
      y := ← fr "y", x, x1 := ← fr "x1", x2 := ← fr "x2", x3 := ← fr "x3", x4 := ← fr "x4" }
  let a : OpenArg Pt := (rd, ⟨← fr "linearization_expected_eval", (all "selector_fold").map toFr⟩,
    (xn * x⁻¹, 1 - xn))
  let fe ← fr "f_eval"
  let v ← fr "v"
  let words (b : Bytes) (reg : String) (i : Nat) : Facts :=
    (List.range (b.size / 32)).map fun j => ((reg, i + j), wordFrom b.data.toList (32 * j))
  let out := words (← bytes "final_com") "data" (p.opening.ix .finalCom) ++
    words (← bytes "f_eval") "data" (p.opening.ix .fEval) ++ words (← bytes "v") "data" (p.opening.ix .v) ++
    words (← bytes "pairing_lhs") "data" (p.opening.ix .pairingLhs) ++
    words (← bytes "pairing_rhs") "data" (p.opening.ix .pairingRhs)
  let inp := openInF c p vk a g
  let dual ← jObject trace "dual_msm"
  let same (n m : String) : Except String Bool := do
    let some P := c.ofEip? (← bytes n) | .error s!"{n} is not a point"
    return c.toCompressed P == (← jHexBytes' (← jString dual m))
  let bad := runBlock p a keccak256 "section" inp (some (inp ++ out)) (openingZ p) (openingC p 0) honest
  return [("one fold for each simple selector", (all "selector_fold").length == p.protocol.selectors.length),
    ("the point sets of the trace", (setPointsT p vk x).toList.map (·.toList) ==
      (all "pcs_point_set").map fun b => (List.range (b.size / 32)).map fun j =>
        toFr (b.extract (32 * j) (32 * j + 32))),
    ("fEvalT is f_eval of the trace", match fEvalT p vk rd a.2.1 with | .ok z => z == fe | .error _ => false),
    ("vT is v of the trace", vT p rd fe == v),
    ("the code: every word of the entry kept, final_com, f_eval, v, both points, no other slot",
      bad.isEmpty),
    ("Rust's DualMSM, left", ← same "pairing_lhs" "left_eval_compressed_hex"),
    ("Rust's DualMSM, right", ← same "pairing_rhs" "right_eval_compressed_hex")]

end Midfall.Corpus.OpeningTrace

open Midfall Midfall.Corpus Midfall.Corpus.OpeningTrace Midfall.Conformance in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  let [circuit, bundle] := args | IO.eprintln "usage: StageOpeningTrace <pin-outputs/circuit> <bundle>"; return 2
  let kats := msmKats
  let c ← match ← Case.read circuit with | .ok c => pure c | .error e => IO.eprintln e; return 2
  let p ← match Midfall.Gen.Plan.of c.input ⟨0, 0, 0, 0, 0⟩ with
    | .ok p => pure p | .error e => IO.eprintln s!"no plan, {repr e}"; return 2
  let trace := jParse (← IO.FS.readFile (System.FilePath.mk bundle / "trace.json"))
  let proof ← IO.FS.readBinFile (System.FilePath.mk bundle / "proof.bin")
  let res : Except String (List OpeningTrace.Check) := do traceChecks p (← trace) proof
  let l ← match res with | .ok l => pure (kats ++ l) | .error e => IO.eprintln s!"FAIL {e}"; return 1
  for (n, b) in l do IO.println s!"{if b then "ok  " else "FAIL"} {n}"
  return if l.all (·.2) then 0 else 1
