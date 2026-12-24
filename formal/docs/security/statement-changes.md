# Proposed statement changes, for the owner to approve or veto

The orchestrator of [DELEGATION.md](DELEGATION.md) writes here every change to a frozen Lean
statement (theorem statement, definition, structure, `variable` line) before applying it. The
owner marks each entry **approved** or **vetoed**. Only an approved entry is applied, after
which the baseline is recorded again with `python3 formal/security/tools/freeze.py record`.

Each entry: id, date, file and declaration, the current text, the proposed text, why (a
counterexample if the statement is false, or the mismatch if it cannot be instantiated), which
headline of `Statements.lean` it affects, status.

(No entry yet.)
