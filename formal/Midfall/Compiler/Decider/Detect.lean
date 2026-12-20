import Midfall.Compiler.Decider.Shell
import Std.Data.String.ToNat

/-! Recover the optional evaluator pin from the Solidity verifier itself.
The full shell parser still checks every token against the detected profile. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider.Shell

open Midfall
open Source (Toks Header Verifier)
open Scope.Grammar (declaration beforeID)

/-- The complete common portion of the header has a fixed token count.
Numeric literals occupy one token regardless of the number of digits. -/
private def throughKey (h : Header) : Toks :=
  start ++ declaration ("EXPECTED_VK_PAYLOAD_LENGTH",h.payload) ++
    declaration ("EXPECTED_VK_LENGTH",h.runtime) ++
    declaration ("EXPECTED_VK_CODEHASH_WORD",h.codehash) ++ hashDecl

private def commonLength := (throughKey ⟨0,0,0,0,[]⟩).length

private theorem common (h : Header) : (throughKey h).length = commonLength := rfl

private def pinFrom : Toks → Pin
  | "address" :: "public" :: "immutable" :: "AUTHORIZED_QUOTIENT" :: ";" ::
    "uint256" :: "internal" :: "constant" :: "EXPECTED_QUOTIENT_LENGTH" :: "=" :: n :: ";" ::
    "uint256" :: "internal" :: "constant" :: "EXPECTED_QUOTIENT_CODEHASH_WORD" :: "=" :: w ::
    ";" :: _ => do
    let size ← n.toNat?
    let hash ← w.toNat?
    return (size, BitVec.ofNat 256 hash)
  | _ => none

/-- Select a candidate profile before parsing. Missing or malformed
declarations fall back to the unpinned parser, whose grammar has no
slot for any of the evaluator declarations. -/
def detect (src : Bytes) : Pin := do
  let ts ← scan src
  pinFrom ((Parity.project ts).drop commonLength)

private theorem pinFrom_some (p : Evaluator.Pin) (tail : Toks) :
    pinFrom (pinDecl p ++ tail) = some p := by
  rcases p with ⟨n,w⟩
  change (do
    let size ← (Nat.repr n).toNat?
    let hash ← (Nat.repr w.toNat).toNat?
    pure (size, BitVec.ofNat 256 hash)) = some (n,w)
  rw [Nat.toNat?_repr,Nat.toNat?_repr]
  simp

private def rest (h : Header) (xs : Source.Table) : Toks :=
  (xs.takeWhile beforeID).flatMap declaration ++
    ["bytes32","public","constant","BUILD_ID","=",toString h.buildId,";"] ++
    (xs.dropWhile beforeID).flatMap declaration

private theorem header_eq (p : Pin) (h : Header) : header p h = throughKey h ++
    (match p with
     | none => rest h h.params
     | some q => pinDecl q ++ rest h (h.params.drop 2)) := by
  cases p <;>
    simp only [header,Scope.Grammar.header,throughKey,start,hashDecl,rest,List.append_assoc]

private theorem header_read (p : Pin) (h : Header) (tail : Toks) :
    pinFrom ((header p h ++ tail).drop commonLength) = p := by
  rw [header_eq,List.append_assoc,← common h,List.drop_left]
  cases p with
  | some q =>
    change pinFrom ((pinDecl q ++ _) ++ tail) = some q
    rw [List.append_assoc,pinFrom_some]
  | none =>
    change pinFrom (rest h h.params ++ tail) = none
    rw [rest]
    cases h.params.takeWhile beforeID <;> rfl

theorem Checked.detected {p : Pin} {src : Bytes} {v : Verifier} (h : Checked p src v) :
    detect src = p := by
  obtain ⟨ts,hs,_,_,he⟩ := h.spelling
  rw [detect,hs]
  change pinFrom ((Parity.project ts).drop commonLength) = p
  rw [he]
  simp only [spell,List.append_assoc]
  exact header_read p v.head _

theorem Checked.unique_pin {p q : Pin} {src : Bytes} {v w : Verifier}
    (h : Checked p src v) (k : Checked q src w) : p = q :=
  h.detected.symm.trans k.detected

#assert_axioms Checked.detected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.unique_pin [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider.Shell

