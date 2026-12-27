# Wave 1b: applying the approved statement changes (2026-12-27)

Shared instructions for the agents resumed to apply proposals C1, C3, C4, C6 and C8 of
[../statement-changes.md](../statement-changes.md). The owner approved all nine proposals on
2026-12-27. The main session applied C2, C5, C7 and C9 itself (`Statements.lean`,
`Witness/CoreToy.lean`, `Assembly/T5.lean`).

`M` is the main worktree: `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`.
`W` is your own worktree, the one you used in wave 1.

## 1. Bring your worktree to the merged state

The main worktree has every wave-1 layer merged, plus the four headline changes. Your own wave-1
work is in it already. In `W`:

```bash
cd W
git checkout 55a25ad0 -- formal
git clean -fd formal/security/MidfallSecurity formal/docs
git apply M/formal/security-prototypes/_handoff/base-wave1b.patch
git add -A formal
```

The last line stages the merged state, so that `git diff` shows only what you change from here.
Do not commit. Check: `git diff --cached --stat | tail -1` should say about 70 files changed.

## 2. Building

Four agents build at once on a 32 GiB machine. **Never run `lake build` with no target, and never
build a `Witness` module or `MidfallSecurity` (the root)**: `Witness/Stated.lean` pulls in six
kernel checks of 6 to 14.5 GB each. Build your own modules by name, from `W/formal/security`:
`lake build MidfallSecurity.Core.Sampler MidfallSecurity.Core.Batch …`, and every module that
imports one you changed (grep for the import), except the `Witness` ones. The main session builds
everything after the merge.

## 3. The rules (as in wave 1)

- Only your own files. The approved statement change is exactly the one in
  `statement-changes.md`; if a proof needs a different statement, stop and report it, do not
  change the statement further.
- No `axiom`, no `native_decide`. Docstrings and proof strategy as in SPEC.md §13.4.
- `python3 tools/freeze.py check` (from `W/formal/security`) must list as CHANGED only the
  declarations of your proposal.

## 4. Hand-off

```bash
cd W && git add -N formal && git diff -- formal > M/formal/security-prototypes/_handoff/<layer>-wave1b.patch
```

Then a report of at most 250 words: the new statements, word for word; what you proved; what is
left with `sorry` and why; what the freeze check lists.
