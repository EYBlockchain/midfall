# P3b — Counting core lemmas (prototype)

Status: IN PROGRESS (written as the work goes; sections below are filled when a file compiles).

Files: `formal/security-prototypes/counting-core/` (self-contained, `import Mathlib` only).
Compile: `cd formal && lake env lean security-prototypes/counting-core/<file>.lean`.

Planned files:

- `RootCount.lean` — items 1, 2, 4 (univariate root counting, random combination, vanishing on the
  domain, quotient step).
- `Permutation.lean` — item 3 (two-variable counting through Mathlib's Schwartz-Zippel, grand-product
  core, copy constraints).
- `Telescope.lean` — item 5 (grand-product telescoping).
- `BadCount.lean` — the proposed reusable "bad challenge count" interface.

(results follow)
