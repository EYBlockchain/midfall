# P2. Prototype: a kernel-checked accepted run of the Reference verifier on a toy pairing

Status: written section by section while the prototype ran (2026-12-24). Sections marked
"pending" were not reached. Files: `formal/security-prototypes/toy-accept/`.

## 0. Result in five lines

* **Yes, it is feasible, and cheap.** `verifyMsgs env toyHash Features.solidity params vk inst
  msgs = .ok ()` is a theorem checked by Lean's kernel with `decide +kernel`, in about 10 s and
  under 2 GB above the import baseline, for a gate-only circuit over `ZMod 7681` (see §4 for the
  larger circuits). Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
* The control (one flipped evaluation gives `.error (.error .opening)`) is a theorem by the same
  method at the same cost.
* `decide` without `+kernel`, `rfl` and `with_unfolding_all rfl` all fail (§4).
* The honest proof is computed by a 60-line Lean fixture that calls the verifier's own stages to
  find the challenges; it needs no copy of the read schedule (§3).
* Nothing in `Midfall/` had to change. The toy pairing of `test/corpus/ToyPairing.lean`
  generalises to any prime in 40 lines with all fields proved.

## 1. Setting

File `Base.lean`.

| Piece | Definition | Notes |
| --- | --- | --- |
| Group | `ToyG p := Multiplicative (ZMod p)` | a point is its discrete logarithm |
| Instances | `PrimeOrderWith (ToyG p) p`, `Module (ZMod p) (Additive (ToyG p))`, `AdmissiblePairing (ToyG p) (ToyG p) (ToyG p)` | copied from `ToyPairing.lean` with `r` replaced by `p`; the proofs use `p` only through `Nat.card_zmod` and `one_ne_zero`. No `sorry`, no `axiom`. |
| Pairing | `toyE a b = a * b` | generators are the points of logarithm 1 |
| SRS | `ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd tau)`, `tau = 3001` | the commitment of `f` is `f(tau)` |
| Codec | `toyCodec`: the logarithm, big-endian, 48 bytes on the wire, 128 bytes absorbed | the widths of the real layout |
| Hash | `toyHash b = (fold over the bytes of acc * 131 + byte + 7 mod 1000003, from 5381)` as a 256-bit word | a fixed computable `Bytes → H256` |
| Prime | `p = 7681` (`7680 = 2^9 * 3 * 5`) | see below |

**Why 7681.** The verifier needs: a `2^k`-th root of unity (`k = 4` here; `EvaluationDomain::new`
also needs two-adicity at least `extended_k`, 5 for degree 3 and 6 for degree 5 at `k = 4`);
`FieldConsts.numBits` (the only field constant the verifier reads: `grep` for `fc.` in
`Exec/` and `Exec/Kzg/` finds `numBits` in `MultiOpen.lean` only, and `zeta`, `rootOfUnity`, `s`
in `EvaluationDomain.new`, which the verdict does not call); and `delta`, read by the permutation
argument, which must have order at least the number of permutation columns for the cosets
`delta^i * H` to be distinct. `p = 7681` has two-adicity 9, a cube root of unity (`zeta`), and
`delta = 17^512` of order 15; 17 is a multiplicative generator (checked by `#eval`). Its
`numBits = 13` gives a truncation width of `ceil(ceil(13/8)/2) = 1` byte, so the
`truncated-challenges` branch really truncates (`x1`, `x3`, `x4` are below 256). Primes that do
not fit: 17 (two-adicity 4, too small for `k = 4`), 257 and 65537 (`p - 1` a power of two: no
`zeta`, and `delta` of order 1, so no permutation argument with two columns), 97 and 193
(`delta` of order 3).

`Fact (Nat.Prime 7681)` is `⟨by norm_num⟩`.

The domain is written as a literal (`dom`: `n = 16`, `omega = 7098`, two quotient limbs) and
`#guard`ed equal, field by field, to `EvaluationDomain.new fc 3 4`.

## 2. Circuit, step 1: one advice column, one gate

File `Gate.lean`.

* `num_fixed_columns = 1` (`q`), `num_advice_columns = 1` (`a`), `num_instance_columns = 2`
  (column 0 is the committed instance, which `verifyMsgs` fixes to the identity; column 1 is the
  public-input column), no selector, no permutation column, no lookup, no trash argument, no
  challenge, one phase.
* Gate: `q(X) * (a(X)^2 - inst(X)) = 0`. Queries: `a`, `q`, and instance column 1, each at the
  current row.
* `cs.degree = 3` (the permutation argument's constant 3 and the gate's 3), `cs_degree = 3`, so
  two quotient limbs. `cs.blindingFactors = 6` (computed by the port), so `l_last` is row
  `n - 7 = 9` and rows 0 to 8 are usable. **`k = 3` is the structural minimum** (the Lagrange
  prelude needs the `bf + 2 = 8` rotations `-7..0` to be distinct rows), but it leaves one usable
  row; `k = 4` is used.
* Witness: public inputs `[4, 9, 25]`, `a = [2, 3, 5, 0, …, 0]` on the usable rows and arbitrary
  values `11..17` on the seven unusable rows, `q = 1` on rows 0 to 8 and 0 after. The gate
  polynomial vanishes on the domain; the fixture checks that the remainder of the division by
  `X^n - 1` is zero.
* Key: `fixed_commitments = [q(tau)] = [5105]`, `transcript_repr = 4242` (a free value in the
  port), `Features.solidity` (committed instances on, truncated challenges on, one commitment per
  quotient limb), `dummyQueries = false`.

The proof is eight messages: `[a] = 5306`, the two limbs `2288, 206`, `a(x) = 2234`,
`q(x) = 3875`, `f_com = 943`, `q_1(x3) = 2423`, `pi = 3425` (points written as logarithms). There
is one point set (everything is opened at `x`).

## 3. The honest proof

`proveGates` in `Gate.lean` (gate-only keys) and `prove` in `Full.lean` (pending, §5).

It is a test fixture. What it does itself: interpolate the columns, evaluate the gate
expressions on polynomials (`Expression.evaluate` with polynomial callbacks, so the gate is read
from the key and not retyped), combine them with `y`, divide by `X^n - 1`, split into limbs of
`n - 1` coefficients, evaluate the columns at the rotated `x`.

What it takes from the verifier:

* **The challenges.** For each round it runs the verifier's own stage (`parseTrace`,
  `Verifier.readAlgebra`, `phaseA`, `phaseB`, `phaseC`) on the messages produced so far followed
  by zero bytes, and reads the challenge off the result. A challenge depends only on what was
  absorbed before it, so the padding is harmless. No second copy of the read schedule exists.
* **The multi-open's combined polynomials.** The commitment of `f` is `f(tau)` and the verifier
  is linear in the commitments, so running `Verifier.linearize`, `constructIntermediateSets` and
  `MultiPrepare.buildQ` on "commitments at `z`" gives `q_i(z)`. At `z = tau` these are the
  verifier's own `q_coms`; at `z = x3` they are the `q_evals_on_x3` messages. The fixture checks
  that its queries at `tau` equal the verifier's.
* **`f_com` and `pi`**, from the trapdoor: `f(tau) = MultiPrepare.fEval pointSets qEvalSets
  (q_i(tau)) x2 tau` and `pi = (P(tau) - v) / (tau - x3)`.

**Limit, to state in the spec.** The last item computes the two quotient commitments from the
verifier's equation and `tau`, not by polynomial division. They are the honest commitments
exactly when every evaluation in the proof is the true evaluation of the committed polynomial,
which holds here by construction (each is `Poly.eval` of the polynomial). The same formulas
applied to false evaluations give an accepted forgery (finding D6). So the witness shows "the
verifier accepts an honestly generated PIOP transcript under a known-trapdoor SRS"; it does not
exercise a prover-side polynomial division for the multi-open.

## 4. Checking methods (gate-only circuit)

Machine: Apple silicon, 10 cores, 32 GB, **under load** (two other `lake build`s running), so
times are upper bounds. "Wall" includes about 3.5 s to load the imports; "RSS" is the maximum
resident set size, of which about 2.0 GB is the memory-mapped imports.

| # | Method | Statement | Result | Wall | Max RSS |
| --- | --- | --- | --- | --- | --- |
| G | `#guard isOk (verifyMsgs …)` | compiled evaluation | passes; **evidence, not a theorem** | 3.6 s (whole file, three guards) | 2.1 GB |
| K1 | `ok_of_isOk (by decide +kernel)` | `verifyMsgs … msgsLit = .ok ()` | **theorem** | 13.3 s | 3.7 GB |
| K5 | `openingError_of (by decide +kernel)` | `verifyMsgs … msgsBadEval = .error (.error .opening)` | **theorem** | 9.4 s | 3.8 GB |
| K2 | `by decide` | `isOk (verifyMsgs …) = true` | **fails**: "failed to reduce … reduction got stuck at `match verifyMsgs … with`" | 3.7 s | |
| K3 | `rfl` (term) | same | **fails**: type mismatch after 6 s of elaborator unification | 9.6 s | |
| K4 | `by with_unfolding_all rfl` | `verifyMsgs … = .ok ()` | **fails**: deterministic timeout at `whnf` (200000 heartbeats) | 7.2 s | |

Why each fails or works:

* `decide +kernel` skips the elaborator's evaluation and hands `Decidable.decide (…) = true` to
  the kernel, which ignores reducibility attributes and unfolds everything, including
  definitions by well-founded recursion (`Transcript.readN.go`, `powers.go`,
  `evalsInnerProduct.go` are declared with `termination_by` and are `@[irreducible]`), `ByteArray`
  and `Array` operations (through their Lean definitions), `Nat.toDigits` in `powVartime`, the
  `ZMod 7681` field operations (`Fin` arithmetic on numerals, the extended gcd for inverses), and
  `String` literals in labels and panic sites (carried, never compared on this path).
* `decide` uses the elaborator's `whnf` at default transparency: it stops at the first
  irreducible definition.
* `rfl` / `with_unfolding_all rfl` use the elaborator's definitional-equality check, which is far
  slower than the kernel's on this term and runs out of heartbeats.
* `Except Fault Unit` has no `DecidableEq` (`Fault` and `Error` derive nothing), so the statement
  `… = .ok ()` is reached through a Boolean test and a two-line lemma (`ok_of_isOk`,
  `openingError_of`). The spec can keep that pattern or add `deriving DecidableEq` in the
  security layer's own wrapper.

`native_decide` was not used anywhere.

(Sections 5 to 8 follow as the work proceeds.)
