import MidfallSecurity.Witness.Full
import MidfallSecurity.Witness.GateLit

/-!
# Witness.FullLit: the proofs of `Full.lean` written out as numerals

## Purpose
Layer I (non-vacuity, T8). The fixture `proveFull` is too heavy for the kernel (prover and
verifier together did not finish in 400 s, chapter I §3), so every proof that a kernel-checked
theorem of layer I is about is written here as a list of numerals, computed once by compiled
evaluation (`#eval`) and pasted in. A theorem about a literal asks the kernel to run the verifier
only.

## Main definitions
* `permLit`, `lookupLit`, `trashLit`, `fullLit`: the honest proofs of the four configurations of
  `csWith` (gate with copy constraint, with lookup, with trash argument, all three), public
  inputs `inst = [4, 9, 25]`.
* `permBadLit`, `lookupBadLit`, `trashBadLit`, `fullBadLit`: the fixture's output for the same
  configurations with the witness value `a₂ = 6` (so the gate fails on row 2).
* `forgedLit`: the fixture's forgery (trapdoor openings) of the false statement `instFalse`.
* `setupAt5`, `msgsSrsForged`, `srsForgedLit`: a prover that knows `σ = 5`, uses the key of the
  full configuration (committed under `tau = 3001`) and forges `instFalse` against parameters
  built on `σ`.
* `ne_ok_of_isOk_false`: a Boolean test `isOk r = false` gives `r ≠ .ok ()`.

## Main statements
The link lemmas `msgsOf_perm` to `msgsForged_eq`: the fixture's output is the literal. They are
**`sorry`**: the kernel cannot run `proveFull` within the budget (see "Proof strategy"). Each is
checked by `#guard` (compiled evaluation, evidence, not a theorem) just above it.

## Proof strategy
None for the links: their only proof would be the kernel running `proveFull`, which interpolates
two polynomials on 64 points and runs the verifier's query assembly 64 times; the attempt with
the copy constraint (`security-prototypes/I-nonvacuity/kfull.lean`) was killed at 400 s.

## Assumptions
None. The links are `sorry`, so every theorem that uses one depends on `sorryAx`.

## References
SECURITY-SPEC §8 (V1, V3, V7); chapter `docs/security/I-nonvacuity.md`; `GateLit.lean` (the same
pattern for the gate-only run).
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- A Boolean test `isOk r = false` refutes `r = .ok ()`. Used by the rejected controls. -/
theorem ne_ok_of_isOk_false {r : Except Fault Unit} (h : isOk r = false) : r ≠ .ok () := by
  intro hr
  rw [hr] at h
  exact absurd h (by simp [isOk])

/-- Equality of two message lists as a Boolean, for `#guard`. -/
def msgsBeq (l l' : List (Msg F G)) : Bool :=
  l.length == l'.length && (List.zip l l').all (fun (a, b) => msgBeq a b)

/-! ## Honest proofs -/

/-- The honest proof for the gate and the copy constraint `(a, 1) = (b, 0)`
    (`csWith true false false`): 23 messages. -/
def permLit : List (Msg F G) :=
  [.g1 (.ofAdd 2779), .g1 (.ofAdd 7063), .g1 (.ofAdd 6138), .g1 (.ofAdd 7393), .g1 (.ofAdd 4522),
   .g1 (.ofAdd 125), .fr 2773, .fr 1340, .fr 1731, .fr 3104, .fr 5722, .fr 3367, .fr 982, .fr 235,
   .fr 1844, .fr 3263, .fr 5200, .fr 2208, .g1 (.ofAdd 4778), .fr 5537, .fr 1561, .fr 4922,
   .g1 (.ofAdd 4197)]

/-- The honest proof for the gate and the lookup `a ∈ T` (`csWith false true false`):
    20 messages. -/
def lookupLit : List (Msg F G) :=
  [.g1 (.ofAdd 6789), .g1 (.ofAdd 7063), .g1 (.ofAdd 522), .g1 (.ofAdd 6450), .g1 (.ofAdd 4523),
   .g1 (.ofAdd 5526), .g1 (.ofAdd 3498), .fr 2460, .fr 473, .fr 4922, .fr 5602, .fr 6376,
   .fr 6127, .fr 3758, .fr 3622, .fr 22, .g1 (.ofAdd 4697), .fr 4809, .fr 7584, .g1 (.ofAdd 5891)]

/-- The honest proof for the gate and the trash argument `b ∈ {0, 3}` where `qt = 1`
    (`csWith false false true`): 14 messages. -/
def trashLit : List (Msg F G) :=
  [.g1 (.ofAdd 6789), .g1 (.ofAdd 7063), .g1 (.ofAdd 6371), .g1 (.ofAdd 3644), .g1 (.ofAdd 7257),
   .fr 1523, .fr 2986, .fr 2867, .fr 3880, .fr 1160, .fr 7360, .g1 (.ofAdd 7354), .fr 683,
   .g1 (.ofAdd 3561)]

/-- The honest proof for the joint circuit (`csWith true true true`): 32 messages. -/
def fullLit : List (Msg F G) :=
  [.g1 (.ofAdd 6757), .g1 (.ofAdd 7063), .g1 (.ofAdd 5034), .g1 (.ofAdd 6506), .g1 (.ofAdd 1239),
   .g1 (.ofAdd 1702), .g1 (.ofAdd 1317), .g1 (.ofAdd 6371), .g1 (.ofAdd 3085), .g1 (.ofAdd 28),
   .fr 6129, .fr 2329, .fr 6415, .fr 4685, .fr 3856, .fr 422, .fr 6648, .fr 683, .fr 2523,
   .fr 4663, .fr 2280, .fr 6943, .fr 3866, .fr 1870, .fr 4576, .fr 6702, .fr 3583,
   .g1 (.ofAdd 2522), .fr 912, .fr 2336, .fr 6711, .g1 (.ofAdd 1214)]

/-! ## The fixture's output on a bad witness (`a₂ = 6`) -/

/-- The fixture's output for `csWith true false false` with `a₂ = 6`. -/
def permBadLit : List (Msg F G) :=
  [.g1 (.ofAdd 4815), .g1 (.ofAdd 7063), .g1 (.ofAdd 3802), .g1 (.ofAdd 3661), .g1 (.ofAdd 2225),
   .g1 (.ofAdd 3822), .fr 7319, .fr 6494, .fr 6247, .fr 884, .fr 5696, .fr 2348, .fr 6952, .fr 40,
   .fr 808, .fr 7114, .fr 5165, .fr 6853, .g1 (.ofAdd 2892), .fr 2818, .fr 1531, .fr 1657,
   .g1 (.ofAdd 3197)]

/-- The fixture's output for `csWith false true false` with `a₂ = 6`. -/
def lookupBadLit : List (Msg F G) :=
  [.g1 (.ofAdd 1144), .g1 (.ofAdd 7063), .g1 (.ofAdd 1584), .g1 (.ofAdd 1118), .g1 (.ofAdd 1858),
   .g1 (.ofAdd 4071), .g1 (.ofAdd 4599), .fr 368, .fr 6162, .fr 1233, .fr 4410, .fr 7318,
   .fr 6164, .fr 1151, .fr 4175, .fr 75, .g1 (.ofAdd 111), .fr 4035, .fr 5401, .g1 (.ofAdd 615)]

/-- The fixture's output for `csWith false false true` with `a₂ = 6`. -/
def trashBadLit : List (Msg F G) :=
  [.g1 (.ofAdd 1144), .g1 (.ofAdd 7063), .g1 (.ofAdd 6371), .g1 (.ofAdd 1595), .g1 (.ofAdd 2170),
   .fr 3346, .fr 3090, .fr 4115, .fr 5716, .fr 2291, .fr 2919, .g1 (.ofAdd 404), .fr 6093,
   .g1 (.ofAdd 6637)]

/-- The fixture's output for `csWith true true true` with `a₂ = 6`. -/
def fullBadLit : List (Msg F G) :=
  [.g1 (.ofAdd 1112), .g1 (.ofAdd 7063), .g1 (.ofAdd 6096), .g1 (.ofAdd 5234), .g1 (.ofAdd 2807),
   .g1 (.ofAdd 2211), .g1 (.ofAdd 2989), .g1 (.ofAdd 6371), .g1 (.ofAdd 4849), .g1 (.ofAdd 6465),
   .fr 4862, .fr 4147, .fr 7288, .fr 6554, .fr 3842, .fr 5320, .fr 5304, .fr 4295, .fr 7374,
   .fr 2797, .fr 841, .fr 1410, .fr 173, .fr 4746, .fr 6316, .fr 393, .fr 903, .g1 (.ofAdd 7565),
   .fr 7322, .fr 928, .fr 2895, .g1 (.ofAdd 7385)]

/-! ## Forgeries -/

/-- The forged proof of `instFalse = [4, 9, 17]` under the known secret `tau` (`msgsForged`). -/
def forgedLit : List (Msg F G) :=
  [.g1 (.ofAdd 6757), .g1 (.ofAdd 7063), .g1 (.ofAdd 5034), .g1 (.ofAdd 2252), .g1 (.ofAdd 6338),
   .g1 (.ofAdd 1342), .g1 (.ofAdd 6573), .g1 (.ofAdd 6371), .g1 (.ofAdd 1207), .g1 (.ofAdd 2560),
   .fr 4597, .fr 6135, .fr 3648, .fr 2971, .fr 3025, .fr 945, .fr 679, .fr 5304, .fr 1400,
   .fr 781, .fr 266, .fr 1108, .fr 3769, .fr 7606, .fr 6284, .fr 5527, .fr 2771, .g1 (.ofAdd 191),
   .fr 2659, .fr 2952, .fr 1823, .g1 (.ofAdd 4601)]

/-- A prover's view in which the setup scalar is `σ = 5` while the key stays the one committed
    under `tau = 3001`: what a prover holds when the parameters are built on a scalar it knows
    and the key was made with another one. -/
def setupAt5 : Setup 7681 := { setupOf true true true with tau := 5 }

/-- The fixture's forgery of `instFalse` from `setupAt5` (commitments and openings at `σ = 5`). -/
def msgsSrsForged : List (Msg F G) :=
  match proveFull setupAt5 instFalse (tablesOf true true true) true with
  | .ok r => r.1
  | .error _ => []

/-- `msgsSrsForged` as numerals: 32 messages. -/
def srsForgedLit : List (Msg F G) :=
  [.g1 (.ofAdd 1361), .g1 (.ofAdd 4237), .g1 (.ofAdd 2567), .g1 (.ofAdd 585), .g1 (.ofAdd 1220),
   .g1 (.ofAdd 1601), .g1 (.ofAdd 2623), .g1 (.ofAdd 3749), .g1 (.ofAdd 391), .g1 (.ofAdd 3207),
   .fr 636, .fr 2660, .fr 6527, .fr 3004, .fr 4353, .fr 5199, .fr 5806, .fr 6176, .fr 917,
   .fr 3478, .fr 1417, .fr 3050, .fr 2414, .fr 6177, .fr 298, .fr 1994, .fr 6163,
   .g1 (.ofAdd 814), .fr 1711, .fr 2189, .fr 2521, .g1 (.ofAdd 7142)]

/-! ## The literals are the fixture's output

Each `#guard` is compiled evaluation: evidence, not a theorem. The link lemmas below state the
same equalities and are `sorry` (module docstring, "Proof strategy"). -/

#guard msgsBeq (msgsOf true false false) permLit
#guard msgsBeq (msgsOf false true false) lookupLit
#guard msgsBeq (msgsOf false false true) trashLit
#guard msgsBeq (msgsOf true true true) fullLit
#guard msgsBeq (msgsOf true false false 6) permBadLit
#guard msgsBeq (msgsOf false true false 6) lookupBadLit
#guard msgsBeq (msgsOf false false true 6) trashBadLit
#guard msgsBeq (msgsOf true true true 6) fullBadLit
#guard msgsBeq msgsForged forgedLit
#guard msgsBeq msgsSrsForged srsForgedLit

/-- The fixture's honest proof for the copy-constraint configuration is `permLit`.
    `sorry`: the kernel cannot run `proveFull` in budget; checked by `#guard` above. -/
theorem msgsOf_perm : msgsOf true false false = permLit := by
  sorry

/-- The fixture's honest proof for the lookup configuration is `lookupLit`. `sorry`, as
    `msgsOf_perm`. -/
theorem msgsOf_lookup : msgsOf false true false = lookupLit := by
  sorry

/-- The fixture's honest proof for the trash configuration is `trashLit`. `sorry`, as
    `msgsOf_perm`. -/
theorem msgsOf_trash : msgsOf false false true = trashLit := by
  sorry

/-- The fixture's honest proof for the joint configuration is `fullLit`. `sorry`, as
    `msgsOf_perm`. -/
theorem msgsOf_full : msgsOf true true true = fullLit := by
  sorry

/-- The fixture's output on the bad witness, copy-constraint configuration, is `permBadLit`.
    `sorry`, as `msgsOf_perm`. -/
theorem msgsOf_perm_bad : msgsOf true false false 6 = permBadLit := by
  sorry

/-- The fixture's output on the bad witness, lookup configuration, is `lookupBadLit`. `sorry`,
    as `msgsOf_perm`. -/
theorem msgsOf_lookup_bad : msgsOf false true false 6 = lookupBadLit := by
  sorry

/-- The fixture's output on the bad witness, trash configuration, is `trashBadLit`. `sorry`, as
    `msgsOf_perm`. -/
theorem msgsOf_trash_bad : msgsOf false false true 6 = trashBadLit := by
  sorry

/-- The fixture's output on the bad witness, joint configuration, is `fullBadLit`. `sorry`, as
    `msgsOf_perm`. -/
theorem msgsOf_full_bad : msgsOf true true true 6 = fullBadLit := by
  sorry

/-- The fixture's forgery is `forgedLit`. `sorry`, as `msgsOf_perm`. -/
theorem msgsForged_eq : msgsForged = forgedLit := by
  sorry

end Midfall.Security.Witness
