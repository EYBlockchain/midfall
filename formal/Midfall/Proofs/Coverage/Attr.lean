import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Midfall.Proofs.Coverage.Attr: the state simp set

## Purpose
Declares the simp attribute `st_simp`, the state simp set. A composition of block triples has one
kind of obligation (PLAN §3, decision 44): the next block's precondition holds of the previous
block's post, a function of the state before it. `simp [st_simp, <the posts of the families
involved>]` discharges most of them: the set holds the library's lookup and membership lemmas
(`look_kset`, `look_scopeK`, `look_cons`, `look_keepK`, `List.mem_cons`, `List.mem_append`), the
expression checks (`AExpr.ok`, `AExpr.stat`, `slotOk`, `Layout.addr`), the erasure of decorated
expressions, and the posts of the library's own rules (`cursorQ`, `letLow`, `stPost`, `botF`).
A family's posts (`advEnd`, `sqPost`, `x4U`, `siPost`, …) are not in the set: they are named at
the use site, so that a composition says which blocks it joins. Layer: coverage (SPEC §3, §11).

The declaration is alone in this file because a simp attribute cannot be used in the file that
declares it.

## Main definitions
* `st_simp`: the simp attribute.

## Main statements
None.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §18.8; PLAN §3 decisions 44 and 46. The members are tagged in
`Midfall.Proofs.Coverage.Seq` (library lemmas stated elsewhere) and where they are stated.
-/

/-- The state simp set: lookups, scope membership, expression checks and the library's posts, for
    the obligations between consecutive blocks of a composition. -/
register_simp_attr st_simp
