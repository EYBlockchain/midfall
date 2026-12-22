import Midfall.Ir.Helpers
import Midfall.Ir.Names

/-!
# Midfall.Ir.Blocks.Opening: the opening family (the `x4` powers and `v`, the `scalar_inv` call)

## Purpose
The builders of the multi-open block family (SPEC §8), each written once as a decorated code
value (`PCode`) that is both printed and proved about (SPEC §9, "Text"; PLAN §3 decision 42),
next to their erasures and the lemmas that link the two. Every builder here is printed by the
text test (`test/text`) and compared with the deployed contract. The acceptance triples are in
`Midfall.Proofs.Coverage.Blocks.Opening`, the meanings in
`Midfall.Proofs.Algebra.Meaning.Opening`. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `x4BlockPC nSets trunc fEval`: the `x4` powers and `v`, for `nSets` point sets, with the powers
  truncated to 128 bits when `trunc`. Its indexed names are built with `idxName`
  (`Midfall.Ir.Names`).
* `x4GluePC cA ic`: `let x4 := mload(X4_MPTR)`, the read of the challenge before the block.
* `siCallPC y x s`: the call site `let y := scalar_inv(x)`, whose precompile call is site `s`.
* The erasure of `x4BlockPC`, in pieces: `pw k` (the name `x4_pow_k`), `amm`, `x4Pows`,
  `vTerm`, `qEval`.

For `nSets = 2`, `trunc = true`, `x4BlockPC` prints

```
let x4_pow_full := 1
x4_pow_full := mulmod(x4_pow_full, x4, r)
let x4_pow_1 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
x4_pow_full := mulmod(x4_pow_full, x4, r)
let x4_pow_2 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
let v := calldataload(Q_EVAL_CPTR)
v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x20)), x4_pow_1, r), r)
v := addmod(v, mulmod(mload(F_EVAL_MPTR), x4_pow_2, r), r)
```

as `kzg/mod.rs:1556-1582` writes it. In words: `x4_pow_s = trunc(x4^s)` (or `x4^s`), and
`v = Σ_{s<nSets} q_s · x4_pow_s + f · x4_pow_nSets mod r`, where `q_s` is the `s`-th word at
`Q_EVAL_CPTR` in calldata (`x4_pow_0 = 1`) and `f` is the word at `F_EVAL_MPTR`.

| Slot | Use |
| --- | --- |
| `fEval[0]` (`F_EVAL_MPTR`) | read: `f` |
| `ch[ic]` (`X4_MPTR`) | read by `x4GluePC`: the challenge `x4` |

Calldata words `Q_EVAL_CPTR + 32 s`, `s < nSets`, are read. No memory is written, no loop.
`Q_EVAL_CPTR` is a local variable in upper case (`docs/contract-improvements.md`, D4); the
region name `fEval` is a placeholder until the layout names it.

`siCallPC "dx0_inv" "dx0" s` prints `let dx0_inv := scalar_inv(dx0)`. The helper's slots:

| Slot | Use | Meaning |
| --- | --- | --- |
| `fr[0 … 5]` (`0x2600 …`) | written | the modexp frame `[32, 32, 32, x, r - 2, r]` |
| `fr[0]` | written by the precompile, then read | `x^(r-2) mod r`, the inverse of `x` |

Zero reverts before the call; a failed call or a short answer reverts after it.

## Main statements
* `x4BlockPC_toACode`: the `x4` block, decorations dropped, is `x4Pows`, `let v`, the middle
  terms and the last term.
* `siCallPC_toACode`, `x4GluePC_toACode`: the call site and the glue, decorations dropped (`rfl`).

## Proof strategy
`toACodeL` distributes over the list operations (`toACodeL_append`, `toACodeL_map`,
`toACodeL_flatMap`); the rest is `rfl`.

## Assumptions
None.

## References
SPEC §8, §9 ("Text"); Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1551-1582`
(`truncated_challenges`, `n_sets`); deployed contract lines 3193 (`let x4`), 3197–3213 (`nSets = 5`,
truncated), 3181 (`let dx0_inv := scalar_inv(dx0)`).
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- The `x4` powers and `v`. Rust parameters: `n_sets` (`nSets`) and `truncated_challenges`
    (`trunc`); `fEval` is `F_EVAL_MPTR`'s value, the address of `rf[i]`. -/
def x4BlockPC (nSets : Nat) (trunc : Bool) (fEval : Nat) (rf : RegionName := "fEval")
    (i : Nat := 0) : List PCode :=
  let pows : List PCode :=
    if trunc then
      .letE "x4_pow_full" (pd 1) :: (List.range nSets).flatMap fun k =>
        [.assign "x4_pow_full" (pmulmod (pv "x4_pow_full") (pv "x4") (pv "r")),
         .letE (idxName "x4_pow_" (k + 1))
           (.op2 .and (pv "x4_pow_full") (pm 0xffffffffffffffffffffffffffffffff))]
    else
      .letE (idxName "x4_pow_" 0) (pd 1) :: (List.range nSets).map fun k =>
        .letE (idxName "x4_pow_" (k + 1))
          (pmulmod (pv (idxName "x4_pow_" k)) (pv "x4") (pv "r"))
  let term (e : PExpr) (s : Nat) : PCode :=
    .assign "v" (.op3 .addmod (pv "v") (pmulmod e (pv (idxName "x4_pow_" s)) (pv "r")) (pv "r"))
  pows ++ [.letE "v" (.cd (pv "Q_EVAL_CPTR"))] ++
    (List.range (nSets - 1)).map
      (fun k => term (.cd (padd (pv "Q_EVAL_CPTR") (pm (32 * (k + 1))))) (k + 1)) ++
    [term (.load (pn "F_EVAL_MPTR" fEval) rf i) nSets]

/-- `let x4 := mload(X4_MPTR)`: the read of the challenge `x4` from its slot `rc[ic]`, whose
    address is the constant `X4_MPTR` of value `cA`. -/
def x4GluePC (cA ic : Nat) (rc : RegionName := "ch") : PCode :=
  .letE "x4" (.load (pn "X4_MPTR" cA) rc ic)

/-- The call site `let y := scalar_inv(x)`; the helper's precompile call is site `s`, and its frame
    is at `A` (`Midfall.Ir.siI`). -/
def siCallPC (y x : String) (s : Nat) (A : Nat := 0x2600) : PCode :=
  .call true [y] "scalar_inv" [pv x] (siI s A)

/-! ### The erasure -/

/-- The name of power `k`: `x4_pow_k`. -/
abbrev pw (k : Nat) : String := idxName "x4_pow_" k

/-- `mulmod(a, b, r)`, erased. -/
abbrev amm (a b : AExpr) : AExpr := .op3 .mulmod a b (av "r")

/-- The powers, erased: with `trunc`, `x4_pow_full` runs the product and `x4_pow_k` is its low
    128 bits; without, `x4_pow_0 := 1` and `x4_pow_{k+1} := x4_pow_k · x4`. -/
def x4Pows (trunc : Bool) (nSets : Nat) : List ACode :=
  if trunc then
    .letE "x4_pow_full" (al 1) :: (List.range nSets).flatMap fun k =>
      [.assign "x4_pow_full" (amm (av "x4_pow_full") (av "x4")),
       .letE (pw (k + 1)) (.op2 .and (av "x4_pow_full") (al mask128))]
  else .letE (pw 0) (al 1) :: (List.range nSets).map fun k =>
    .letE (pw (k + 1)) (amm (av (pw k)) (av "x4"))

/-- `v := addmod(v, mulmod(e, x4_pow_s, r), r)`, erased. -/
def vTerm (e : AExpr) (s : Nat) : ACode :=
  .assign "v" (.op3 .addmod (av "v") (amm e (av (pw s))) (av "r"))

/-- The evaluation of set `s ≥ 1`: `calldataload(add(Q_EVAL_CPTR, 32 s))`, erased. -/
abbrev qEval (s : Nat) : AExpr := .cd (aadd (av "Q_EVAL_CPTR") (al (32 * s)))

/-- **The erasure of the `x4` block**: the powers, `let v := calldataload(Q_EVAL_CPTR)`, the
    terms of the sets `1 … nSets-1`, and the last term, with `F_EVAL_MPTR`'s word, for every
    `nSets`, both variants and every address `fA`. Used by the block's triple and meaning. -/
theorem x4BlockPC_toACode (nSets : Nat) (trunc : Bool) (fA : Nat) :
    toACodeL (x4BlockPC nSets trunc fA) = x4Pows trunc nSets ++
      [.letE "v" (.cd (av "Q_EVAL_CPTR"))] ++
      (List.range (nSets - 1)).map (fun k => vTerm (qEval (k + 1)) (k + 1)) ++
      [vTerm (.load (al fA) "fEval" 0) nSets] := by
  cases trunc <;> simp only [x4BlockPC, x4Pows, toACodeL_append, toACodeL_map, toACodeL_flatMap,
    toACodeL, Bool.false_eq_true, ite_true, ite_false] <;> rfl

/-- The glue, decorations dropped. -/
theorem x4GluePC_toACode (cA ic : Nat) :
    (x4GluePC cA ic).toACode = .letE "x4" (.load (al cA) "ch" ic) := rfl

/-- The `scalar_inv` call site, decorations dropped. -/
theorem siCallPC_toACode (y x : String) (s A : Nat) :
    (siCallPC y x s A).toACode = .call true [y] "scalar_inv" [av x] (siI s A) := rfl

end Midfall.Ir
