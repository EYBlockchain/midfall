# P1 — the security package and the ArkLib/VCVio audit by the kernel

Status: written section by section; a section marked "(pending)" is not filled yet.

Conventions: `W` = `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`,
`S` = `W/formal/security`, `L` = `W/formal/.lake/packages`. Lean 4.36.0, Lake 5.0.0-src+611c117.
All times are wall times on this machine while other agents were compiling.

## 1. The package (done)

Files, all new, all under `S`:

| File | What |
|---|---|
| `lakefile.toml` | package `midfall-security`; `packagesDir = "../.lake/packages"`; `[[require]] name = "midfall-formal" path = ".."`; one library `MidfallSecurity`; the main package's two `leanOptions` |
| `lean-toolchain` | copy of `W/formal/lean-toolchain` (`leanprover/lean4:v4.36.0`) |
| `lake-manifest.json` | generated from `W/formal/lake-manifest.json`: the same 16 entries at the same revisions, marked `inherited`, the path of `YulSemantics` rewritten to `../vendor/yul-semantics`, and one more entry, `midfall-formal` at `..` |
| `MidfallSecurity.lean` | root of the library |
| `MidfallSecurity/Imports.lean` | imports `Midfall.Reference.Verdict` and `Midfall.Reference.Accepts`; `#check @Midfall.Reference.verify`; one proved fact, `Midfall.Security.verify_accepts_of_accepts` (from `Accepts` to an accepted `verify`), and its `#print axioms` |

The root module name `MidfallSecurity` cannot collide with the main library `Midfall`; the
declarations are in the namespace `Midfall.Security`.

Lake loads the workspace from `S` in about 10 s the first time (it elaborates the four
`lakefile.lean` of mathlib, proofwidgets, CompPoly and VCVio into `S/.lake/config`, nothing in a
shared directory) and fetches nothing: every git package is already at its manifest revision.

## 2. What Lake would rebuild (done) — STOP on the main package

Command (dry, builds nothing): `cd S && lake build --no-build -v +MidfallSecurity.Imports:deps`.
Result: exit code 3, 3510 jobs, **one** target out of date:

```
✖ [3091/3510] Building Midfall.Reference.Exec.Transcript
error: target is out-of-date and needs to be rebuilt
```

Everything else is up to date, in particular **all of mathlib, batteries, aesop, CompPoly, VCVio,
ArkLib (what is compiled of it), YulSemantics and the 20 main-package modules of the closure that
do not import the transcript**. There is no manifest mismatch and no trace mismatch caused by the
new package: the traces were written in another worktree
(`…/worktrees/strange-bun-5f8dce/formal`, the paths are in the replayed logs) and Lake accepts
them here, because a trace hashes contents and options, not paths.

Why `Transcript` is out of date: its recorded source hash is `814e89a10e560964`, the file's hash
now is `6c3f191632ffed66` (read from `Transcript.trace` and from the `Transcript.trace.nobuild`
that `--no-build` writes next to it). The build under `W/formal/.lake/build` dates from
2026-12-23 12:39; commit `3eb2a914` (2026-12-24 00:58, "the fourth review addressed") changed one
line of `Midfall/Reference/Exec/Transcript.lean` (`codecKat_endianness` added to
`transcriptKats_ok`) and 57 other files of `Midfall/`. **The prebuilt main package is one commit
behind its sources.** This is independent of the security package: `lake build` in `W/formal`
would say the same.

What a real `lake build` in `S` would therefore do: rebuild `Midfall.Reference.Exec.Transcript`
and the modules of the closure that import it, **17 of the 37 main-package modules that
`Verdict` and `Accepts` need** (Transcript, TranscriptLog, TranscriptLogSized, VerifyingKey,
Permutation, Logup, Trash, Linearization, Kzg.MultiOpen, Pcs, Verifier, Native, NativeIffMsgs,
Calldata.Codec, AccumulatorVerdict, Verdict, Accepts), overwriting their files in
`W/formal/.lake/build`. In the whole main package 479 of 677 modules are downstream of
`Transcript`.

Decision: **I did not let it run.** It is not the whole main package, but it overwrites existing
files of the shared build while other agents import them with `lake env lean`, and my brief
allows new ArkLib/VCVio files only. Consequences for this prototype:

* Targets that do not import a module downstream of `Transcript` are built with `lake build`
  (the ArkLib audit, the bridge to `Midfall.Reference.Common.Curve`: §3, §4).
* `MidfallSecurity/Imports.lean` is checked with `cd S && lake env lean MidfallSecurity/Imports.lean`
  (7.8 s wall; no file written), against the existing files. It elaborates: `verify` has its
  type, and `verify_accepts_of_accepts` depends on `[propext, Classical.choice, Quot.sound]`.
  So the import path works; only Lake's up-to-date check stands between this and
  `lake build MidfallSecurity`.

How to avoid it: bring the main build up to date once, when no other agent is reading it
(`cd W/formal && lake build`, which rebuilds the 479 modules and is the owner's call), or clone
`.lake/build` from a worktree built at `3eb2a914` or later. After that, `cd S && lake build`
needs nothing from the main package.

Side effect to know: `lake build --no-build` is not read-only. It wrote
`W/formal/.lake/build/lib/lean/Midfall/Reference/Exec/Transcript.trace.nobuild` (the trace it
would have written). I removed that file; nothing else was created outside `S`.

## 3. ArkLib/VCVio audit by the kernel (pending)

## 4. The bridge to `AdmissiblePairing` and `PrimeOrderWith` (pending)

## 5. Build cost and commands (pending)
