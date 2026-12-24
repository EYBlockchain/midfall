/-!
# Core.Challenges: the challenges of a run (CRUDE)

## What this file is
SECURITY-SPEC §5.8: the record of the challenges one run of the verifier derives.

## What it is for
The argument of `Circuit.Satisfied` (`user`) and of every bad set.

## Where it sits
Imports nothing. `Abs.challenges` (the values the hash chain derives) belongs to layer A.

## The main declarations
`Challenges`.

## How to read it
One field per challenge of SPEC §3.2, in schedule order.

## What it does not do
No derivation from the hash. CRUDE SKELETON.
-/

set_option autoImplicit false

namespace Midfall.Security

/-- The challenges of one run, in schedule order (SPEC §3.2). -/
structure Challenges (F : Type) where
  /-- The user challenges, by index. -/
  user : Array F
  /-- LogUp compression. -/
  θ : F
  /-- LogUp and permutation. -/
  β : F
  /-- Permutation. -/
  γ : F
  /-- The trash challenge. -/
  trash : F
  /-- Combination of the identities. -/
  y : F
  /-- Evaluation point. -/
  x : F
  /-- Batching inside a point set. -/
  x1 : F
  /-- Batching across point sets. -/
  x2 : F
  /-- Opening point of `f` (cut to 128 bits when truncation is on). -/
  x3 : F
  /-- Final batching. -/
  x4 : F

end Midfall.Security
