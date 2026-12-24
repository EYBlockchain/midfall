import MidfallSecurity.Witness.Gate

/-!
# Witness.GateLit: the gate-only run as literals

Moved from `security-prototypes/toy-accept/GateLit.lean` (kept there). The key and the proof of `Gate.lean` written out as numerals, so that a theorem about
them does not ask the kernel to run the test prover. `#guard` checks that the literals are what
the prover computes.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- The key of `Gate.lean`, with the fixed commitment `q(tau) = 5105` as a numeral. -/
def vkLit : VerifyingKey F G :=
  { domain := dom, fixedCommitments := #[.ofAdd 5105], permutation := ⟨#[]⟩, cs := cs,
    csDegree := 3, transcriptRepr := 4242 }

/-- The honest proof of `Gate.lean`: the advice commitment, two quotient limbs, `a(x)`, `q(x)`,
    `f_com`, `q_1(x3)`, `pi`. -/
def msgsLit : List (Msg F G) :=
  [.g1 (.ofAdd 5306), .g1 (.ofAdd 2288), .g1 (.ofAdd 206), .fr 2234, .fr 3875,
   .g1 (.ofAdd 943), .fr 2423, .g1 (.ofAdd 3425)]

/-- The same proof with the evaluation `a(x)` changed from 2234 to 2235. -/
def msgsBadEval : List (Msg F G) :=
  [.g1 (.ofAdd 5306), .g1 (.ofAdd 2288), .g1 (.ofAdd 206), .fr 2235, .fr 3875,
   .g1 (.ofAdd 943), .fr 2423, .g1 (.ofAdd 3425)]

#guard (dlog (com tau qPoly)).val == 5105
#guard msgs.length == msgsLit.length && (List.zip msgs msgsLit).all (fun (a, b) => msgBeq a b)

/-- Is the result the opening error? -/
def isOpeningError : Except Fault Unit → Bool
  | .error (.error .opening) => true
  | _ => false

/-- `isOk` decides `= .ok ()` on `Except Fault Unit`. -/
theorem ok_of_isOk {r : Except Fault Unit} (h : isOk r = true) : r = .ok () := by
  cases r with
  | ok u => rfl
  | error e => simp [isOk] at h

/-- `isOpeningError` decides `= .error (.error .opening)`. -/
theorem openingError_of {r : Except Fault Unit} (h : isOpeningError r = true) :
    r = .error (.error .opening) := by
  unfold isOpeningError at h
  split at h
  · rfl
  · exact absurd h (by simp)

-- Compiled evaluation: evidence, not a theorem.
#guard isOk (verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit)
#guard isOpeningError
  (verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsBadEval)

end Midfall.Security.Witness
