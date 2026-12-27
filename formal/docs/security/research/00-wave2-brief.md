# Wave 2: shared brief (2026-12-27)

You are one of several agents, each in its own git worktree, each owning a set of files of the
security track of the Reference verifier. The main session merges your work. Read this file,
then [00-wave-brief.md](00-wave-brief.md) §2 and §5 (rules, report), then your task list.

`M` is the main worktree: `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`
(read-only for you except the hand-off folder). `W` is your worktree, the directory you start in.

## 1. Set up (a few minutes)

Do §1 of [00-wave-brief.md](00-wave-brief.md) (detach at `55a25ad0`, clone the `.lake` folders,
build `MidfallSecurity.Statements`). Then bring the worktree to the merged state of wave 1 and
stage it, so that `git diff` shows only your own changes:

```bash
cd W
git apply M/formal/security-prototypes/_handoff/base-wave1b.patch
git add -A formal
cd formal/security && lake build MidfallSecurity.Statements 2>&1 | tail -1
```

### 1b. Agents started after 13:00 on 2026-12-27

The merged state is committed as `51397ee1`. Do §1 of [00-wave-brief.md](00-wave-brief.md) with
`51397ee1` in place of `55a25ad0`, and skip the patch: your worktree is then the merged state.
Hand off with `git add -N formal && git diff 51397ee1 -- formal > M/formal/security-prototypes/_handoff/<name>-wave2.patch`.

## 2. Differences from the wave-1 rules

- **Building.** Several agents build at once on a 32 GiB machine. Never run `lake build` with no
  target, never build `MidfallSecurity` (the root) or a module under `Witness/` (they pull in
  kernel checks of 6 to 14.5 GB each) unless your task list is layer I's. Build your modules by
  name: `lake build MidfallSecurity.<Module> …`, and the modules that import yours.
- **Statements.** Frozen, as before (`python3 tools/freeze.py check` from `W/formal/security`).
  Your task list says which changes, if any, you may make; nothing else may be CHANGED or
  REMOVED. New declarations are fine.
- **Hand-off**, after every task that compiles, overwriting the previous one:

  ```bash
  cd W && git add -N formal && git diff -- formal > M/formal/security-prototypes/_handoff/<name>-wave2.patch
  ```

- **Sorry count.** Report the number of `sorry`-using declarations in the modules you own, before
  and after (`lake build <your modules> 2>&1 | grep -c "declaration uses"`), not the whole
  package's.
- Papers are in `M/formal/docs/security/research/papers/` (GWC19 2019-953, Haböck 2022-1530,
  BDFG 2020-081, FKL 2017-620, GT20 2020-1351) if your task needs a definition or a proof from
  them; [14-paper-check.md](14-paper-check.md) has the corrected citations.

## 3. A statement that looks false

Stop working on it, write the counterexample in the report and in your chapter, go on with the
next task. The main session decides (decision log in `M/formal/docs/SECURITY-PLAN.md` §3).
