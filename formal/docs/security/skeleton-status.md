# State of the skeleton (2026-12-24, 04:10): crude, compiles

`cd formal/security && lake build` builds the whole package: 55 modules, about 7,500 lines, one
root (`MidfallSecurity.lean`) that imports every module. Lean reports 122 declarations that use
`sorry`. There is no `axiom` and no `native_decide`. The skeleton is crude on purpose (the
user asked for a crude skeleton first): statements that type-check against the real Reference,
one-line docstrings in places, proofs mostly `sorry` with the strategy written above each one.

## Per layer

The `sorry` column counts occurrences of the word, comments included, so it is an upper
bound on the open proofs.

| Layer | Directory | Files | Lines | `sorry` | Chapter | Proved outright |
|---|---|---|---|---|---|---|
| Core | `Core/` | 7 | 1,159 | 8 | [core-status.md](core-status.md) | `Count.lean` (21 lemmas), `denote_chal_irrel`, `atMost_frOfDigest_preimage` |
| Headlines | `Statements.lean` | 1 | 285 | 0 | SPEC §7 | nothing to prove: T1 to T8 as `def … : Prop` over Core's definitions and the record `Layers` |
| A. Refinement | `Abstract/` | 4 | 519 | 6 | [A-refinement.md](A-refinement.md) | `verify_iff_scheduled`: `verify` accepts bytes exactly when they are the wire form of scheduled messages that `verifyMsgs` accepts |
| B. Gates, trash, quotient | `Piop/Vanishing/` | 4 | 680 | 26 | [B-gates-trash-quotient.md](B-gates-trash-quotient.md) | `identities_vanish_of_check`, small examples |
| C. Permutation | `Piop/Permutation/` | 7 | 632 | 19 | [C-permutation.md](C-permutation.md) | `copySatisfied_of_invariant`, `perm_sound_polys` (on `sorry` lemmas), the ArkLib audit |
| D. LogUp | `Piop/Logup/` | 4 | 1,030 | 18 | [D-logup.md](D-logup.md) | the core lemma and its count; `lookup_sound`, `lookups_sound`; the Reference bridge (`lookup_block_complete`, `lookup_block_error_iff`, `lookup_block_zeroSafe`) |
| E. Opening | `Opening/` | 4 | 510 | 19 | [E-opening.md](E-opening.md) | `commit_add`, `commit_C_mul` |
| G. Games | `Game/` | 3 | 540 | 3 | [G-games.md](G-games.md) | `ks_bound` from three `sorry` counting lemmas; chain lemmas |
| H. Accumulator | `Accumulator/` | 4 | 708 | 22 | [H-accumulator.md](H-accumulator.md) | `defect_eq_zero_of_check`, `accumulatorOk_defect` |
| I. Non-vacuity | `Witness/` | 6 | 996 | 12 | [I-nonvacuity.md](I-nonvacuity.md) | **an accepted run checked by the kernel**: `gate_accepts`, `gate_verify_accepts` (byte level) and the rejected control, toy circuit at `p = 7681` |
| Audit | `Audit/` | 8 | 390 | 8 | P1 report | `KzgBridge.lean` compiles again, standard axioms only |

## What the crude form does not give yet

- **The record `Layers`.** The headlines use Core's real definitions, but the notions above
  Core (the derived challenges, the abstract verifier, the bad sets, `errPoly`, the games) are
  fields of `Layers` in `Statements.lean`. Nothing fills them yet. Until `Layers.ofLayers` does,
  those parts of T1 to T4 and T7 constrain nothing.
- **Local stand-ins.** Layers A, B, C, D, E and H wrote local stand-ins before Core existed. Each
  is marked in its `Local.lean` and has to be swapped for Core's definition.
- **T1.** It is stated only from left to right, and three rows of `Abs.Accepts` still call the
  Reference's own functions (rule V4).
- **T4 and T6.** T4 is in counting form over finite oracle tables, not in VCVio. T6 is only a
  shape.
- **T8.** Joint non-vacuity (V1) is not proved. `KeyOf`, `EnvOk` and `SrsOf` are not yet proved
  on the toy instance. The accepted runs with a copy constraint, a lookup and a trash argument,
  and the forgery, are stated with `sorry`; they were checked only by `#eval`. Five of the six
  falsifiers of V3 are not stated.

## Findings of the layers, to carry into SPEC §10

- `KeyOf.char` is not needed over `Fr p`: the count holds anyway when `u·K ≥ p` (D).
- The lookup tuples must have a uniform width, a clause of the key's shape (D).
- `DeltaOf E C` (`E.delta = C.δ`) is a new hypothesis; `KeyOf` takes the features (Core).
- The formula for `batchErr` in SPEC §5.3 does not elaborate as written; `Fin n` indexing (H).
- The `x2` count is `|T|·(m − 1)` by a union over points, not `m − 1` (E).
- An explanation must come with each hash query, not only with the output (G).
- The kernel check of the test prover for the gate and copy circuit did not finish in 400 s;
  the remaining accepted runs need the messages written out as numbers first (I).

## How to go on

Each layer's chapter ends with a work-breakdown table. The per-layer tasks are in
[research/00-layer-briefs.md](research/00-layer-briefs.md), after the shared
[research/00-skeleton-brief.md](research/00-skeleton-brief.md).
