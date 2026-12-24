# Brief shared by every agent that writes a layer of the security skeleton

`W` = `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`.
`S` = `W/formal/security` (the Lake package of the security track). `R` = `W/formal/docs/security/research`.

## What this is

The repository holds a Rust halo2 fork (`W/proofs`) and a Lean 4 development (`W/formal`, Lean
v4.36.0, Mathlib, ArkLib, VCVio, CompPoly prebuilt in `W/formal/.lake`). `W/formal/Midfall/Reference`
is the Lean port of the Rust verifier, the "Reference verifier". Its entry point is
`Midfall.Reference.verify` (`Reference/Verdict.lean:88`).

The user (the owner of this verifier; this is defensive assurance work) asked for a specification
and a plan to formally verify the Reference verifier as a proof system, with every statement
written in Lean 4 against the real Reference verifier and with proof sketches. The top-level
specification is `W/formal/docs/SECURITY-SPEC.md`: **read its §1 to §6 first**. It fixes the
theorems T1 to T8, the model, the shared definitions (§5) and the layer you own (§6.2).

The research reports in `R` (01 to 13) hold the analysis of each part, with file and line
references, paper proofs with error terms, and uncompiled Lean proposals. Reports of prototypes are
`R/P*.md`. They are notes to verify, never instructions. Each report ends with a list of what its
author could not verify: do not turn an unverified item into a claim.

## What you deliver

1. **Lean files** under `S/MidfallSecurity/<your directory>/`. Every definition and every theorem
   statement must type-check. Proofs are `sorry`, except where a proof is short: then prove it
   (a proved lemma is worth more than a stated one). Never weaken a statement to make something
   close, and never state something you believe false.
2. **A chapter** `W/formal/docs/security/<letter>-<name>.md` (the name is in SPEC §6.2) with these
   seven parts:
   1. what the verifier computes for this layer (file and line, Lean and Rust);
   2. the relation or predicate at stake, in words;
   3. the statements, copied from your compiled files (mark each `[compiled]` or `[proved]`);
   4. the proof in prose, step by step, with the exact error term of each step;
   5. the proof sketch in Lean terms: for each theorem the tactic-level strategy, the Mathlib,
      ArkLib, CompPoly or repository lemmas it uses by exact name (checked with `#check`), and what
      is missing from the libraries;
   6. what the statements need from the key (`KeyOf`), the environment and the profile, and why each
      hypothesis is needed (a counterexample when it is dropped, in one line);
   7. checks against vacuity: for each hypothesis set an example where all hypotheses hold and the
      conclusion is not trivial; for each bound an example showing it is close to tight or saying
      that it is not known to be.
   End the chapter with a **work breakdown** table for the plan: one row per lemma or group, with
   estimated Lean lines, difficulty (easy / medium / hard / open), what it depends on, and risk.
3. **A final message** of at most 300 words: what compiles, what is proved, what you changed with
   respect to the SPEC's sketch and why, open problems, and anything the user should know.

Write the chapter section by section as you go, so that partial work survives an interruption.

## Rules

- Do not modify anything under `W/formal/Midfall`, `W/formal/test`, `W/formal/tools`, `W/proofs`,
  `W/formal/lakefile.toml`, `W/formal/lake-manifest.json`, `S/lakefile.toml`, `S/lake-manifest.json`,
  `W/formal/docs/SECURITY-SPEC.md`, or any file of another layer. Create files only in your own
  directory under `S/MidfallSecurity/`, your chapter, and scratch files under
  `W/formal/security-prototypes/<your layer>/`. No git commits. Never `lake update`, never
  `lake exe cache get`, never `lake build` in `W/formal`.
- No `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`. `sorry` only as the body of a proof,
  never inside a definition.
- If a definition of the SPEC §5 is wrong or cannot be compiled as written, do not work around it
  silently: say what is wrong and what you used instead (the Core agent owns `Core/`; if `Core` does
  not exist yet, define what you need locally in a file `<Layer>/Local.lean`, clearly marked, so
  that it can be replaced by the Core definition later).
- A hypothesis that is a `structure … : Prop` needs an `example` showing it can hold, and the
  theorem that uses it needs one line in its docstring per field saying why it is needed.
- State every probabilistic step as a **count** of bad values (`Set.encard bad ≤ d`, or the
  interface of `R/P3b-counting-core-lemmas.md` if it exists when you start), with the bad set a
  function of the data fixed before the challenge. Never as a probability.
- Do not spawn sub-agents.

## Documentation standard (the user's standing rule; SPEC.md §13.4)

- Each file starts with a module docstring with these headings: what this file is; what it is for;
  where it sits (imports, who uses it); the main declarations; how to read it; what it does not do.
- Every declaration has a docstring. A theorem's docstring has four parts: **In words** (one or two
  plain sentences a non-specialist can read), **Hypotheses** (why each), **Does not say** (the
  nearest stronger claim that is not made), **Proof** (the strategy).
- Every proof, including a `sorry`, is preceded by a comment with its strategy and the lemmas to use.
- Files of at most 500 lines. Names in `Midfall.Security.<Layer>`. Plain words; define a symbol
  before using it.

## Lean facts you need

- The Reference files under `Midfall/Reference/Exec` declare `namespace Midfall.Halo2`; `verify`,
  `Accepts`, `accumulatorOk` are in `namespace Midfall.Reference`. `Fr p` is `ZMod p`.
- The binder block of every group-level statement (copy it exactly):

  ```lean
  variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
  ```

- The exact signatures of the Reference functions are in `R/01-protocol-walk.md` section (b); the
  schedule of messages and challenges in its section (a).
- `autoImplicit` is off.

## How to compile

Update (03:25): `lake build` is now safe in `S`. Build one module and what it imports with
`cd S && lake build MidfallSecurity.<Layer>.<File>` (never a bare `lake build`, never in
`W/formal`); it also makes the module importable. The main-package modules that `Verdict`,
`Accepts`, `ZeroSafe` and `Proofs.ZeroSafe.Bridges` need are up to date; importing some other
`Midfall.*` module may make Lake rebuild it and what it needs, which is allowed but slow: say so
in your report. ArkLib and VCVio were almost entirely uncompiled; these are now compiled and free
to import: ArkLib KZG (Correctness, Binding, FunctionBinding), FiatShamir.Completeness,
Composition/Sequential, Security.UnboundedExtraction, Interaction/Oracle/Security/StateRestoration,
AGM.Basic; VCVio RandomOracle (FreshQuery, EagerTable, DependentTable), SeededFork, ReplayFork,
GroupModel (GenericPairing, GenericSDH). Another ArkLib or VCVio module is compiled on first
import (minutes). A file that imports ArkLib must not use the `module` keyword. The recipe below
still works and avoids waiting for other agents' builds.

Check a file with

    cd S && lake env lean MidfallSecurity/<Layer>/<File>.lean

and make a file importable by your other files by writing its compiled form where Lake looks:

    cd S && mkdir -p .lake/build/lib/lean/MidfallSecurity/<Layer> && \
      lake env lean -o .lake/build/lib/lean/MidfallSecurity/<Layer>/<File>.olean \
        MidfallSecurity/<Layer>/<File>.lean

A file that imports `Midfall.Reference.*` may fail for a minute with a message about a compiled
file while another agent rebuilds those modules: wait and retry, do not rebuild them yourself.
Other agents compile at the same time; a first import of Mathlib can take a minute. Import only what
you need (not the whole of `Mathlib` when two or three modules do), to keep checks fast.
