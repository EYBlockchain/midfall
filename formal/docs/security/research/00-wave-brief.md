# Shared brief for the agents of the proof waves (2026-12-27)

You are one of several agents, each in its own git worktree, each owning one layer of the
security skeleton of the Reference verifier. The main session merges your work. Read this file
in full, then your layer's task list (in your prompt).

`M` below is the main worktree, read-only for you except for the hand-off folder:
`/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`.
`W` is your own worktree (the directory you start in).

## 1. Set up your worktree (do this first, about two minutes)

Your worktree starts at an old commit without `formal/`. Then:

```bash
cd W
git checkout --detach 55a25ad0
# the Lean builds are untracked: clone them copy-on-write from M (fast, no extra disk)
cp -cR M/formal/.lake formal/.lake
cp -cR M/formal/.toolchain formal/.toolchain 2>/dev/null || true
mkdir -p formal/vendor/yul-semantics && cp -cR M/formal/vendor/yul-semantics/.lake formal/vendor/yul-semantics/.lake 2>/dev/null || true
cp -cR M/formal/security/.lake formal/security/.lake
cd formal/security && lake build MidfallSecurity.Statements 2>&1 | tail -1   # must say "Build completed successfully"
```

If that last build starts compiling Mathlib or many `Midfall.*` modules (more than a few
minutes), stop it and say so in your report: do not try to repair the build. Never
`lake update`, `lake exe cache get`, `lake clean`, nor any `lake` command in `W/formal` itself.

## 2. Rules

Everything in `M/formal/docs/security/DELEGATION.md` §2 ("RULES") holds for you, with these
additions:

- **Your files only.** Edit only your layer's directory under `formal/security/MidfallSecurity/`
  and your layer's chapter `formal/docs/security/<X>-*.md`. Core files are owned by the Core
  agent. `Statements.lean`, `MidfallSecurity.lean`, `tools/`, `freeze-baseline.json` and every
  other layer are read-only for you. If you need something from Core or another layer that is
  not there, define it in your own directory (clearly marked) and say so in the report.
- **Statements are frozen** (`python3 formal/security/tools/freeze.py check`), with one exception:
  phase 1 of your task list (replacing your local stand-ins by Core's definitions) changes
  statements by renaming a stand-in to Core's definition. That is allowed, and only that. Every
  item the freeze check lists as CHANGED must be such a rename. List them all in the report.
  Do not record a new baseline.
- **A statement that looks false**: stop working on it, write the counterexample in the report,
  and go on with the next task. Never prove a different statement in its place.
- **Progress is fewer `sorry`.** Do not move a `sorry` into a new helper lemma and count that as
  progress. A helper lemma left with `sorry` is allowed only if your task list says so, and must
  be listed in the report.
- No `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial`.
- Documentation: `M/formal/docs/SPEC.md` §13.4 (module docstring headings, a docstring per
  declaration, the four-part docstring for exported theorems, a strategy comment before every
  proof longer than a few lines; a comment claims no more than the statement proves).
- Do not spawn sub-agents. No `git commit`, no `git push`, no `git stash` anywhere.
- At most one heavy build at a time (a module under `Witness/` takes up to 4 GB). Eight agents
  share 32 GB.

## 3. Save as you go: the hand-off patch

After every task that compiles, write your whole diff against `55a25ad0` to the hand-off
folder, overwriting the previous one:

```bash
cd W && git add -N formal && git diff 55a25ad0 -- formal > M/formal/security-prototypes/_handoff/<layer>.patch
```

(`<layer>` is your layer's name in your prompt.) This is the only file you write in `M`. If you
are stopped midway, this patch is what is kept, so never leave it pointing at a state that does
not compile.

## 4. Checks before each hand-off

1. `cd W/formal/security && lake build MidfallSecurity.<your modules>`: passes.
2. `python3 W/formal/security/tools/freeze.py check`: OK, or only the phase-1 renames.
3. At the end only: `cd W/formal/security && lake build 2>&1 | grep -c "declaration uses"`,
   the whole package's count of declarations with `sorry`. It was 122 at `55a25ad0`. Report
   your number. Then run a full `lake build` and confirm it ends "Build completed successfully".

## 5. Report (at most 300 words, your final message)

What you proved (names); what you changed in phase 1 (each rename); what is left and why; every
helper lemma left with `sorry`; every statement that looked false, with the counterexample;
anything you needed from Core or another layer; the whole-package `sorry` count; the patch path.
Also update your chapter's work-breakdown table (mark what is done).
