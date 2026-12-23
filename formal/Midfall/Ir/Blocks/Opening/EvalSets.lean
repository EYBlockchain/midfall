import Midfall.Ir.Blocks.Opening.Plan
import Midfall.Ir.Names
import Midfall.Ir.Blocks.Transcript.Segment
import Midfall.Ir.Blocks.Comments.Opening

/-!
# Midfall.Ir.Blocks.Opening.EvalSets: the batched evaluations of a point set

## Purpose
One sub-block of the multi-open section per point set: the claimed evaluations of the set's
commitments, batched with the powers of `x1`, one sum per rotation (the Reference verifier's
`qEvalSets`, `Midfall.Halo2.MultiPrepare.buildQ`). Written once, as decorated code (`PCode`) that
is printed and checked, for every opening schedule. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Opening`; the code
refers to them by name.

## Main definitions
* `evalSetPC S s P`: the sub-block of the set `P`, the `s`-th. It is `rolledPC` (a loop) when the
  set has four commitments or more, `unrolledPC` (straight-line code) otherwise.
* `qName k`: the name of the sum at rotation `k`. `seedPC`, `persistPC`: how both forms start and
  end. `addEvalPC`: one more commitment in one sum.
* `stagePC`: the table of addresses the loop reads. `rollBodyPC`: the body of the loop.

For a set of two commitments and two rotations, `unrolledPC` prints

```
// q_eval_set[1]: 2 commitment(s)
let q_eval_set_0 := mload(0x8700)
let q_eval_set_1 := mload(0x89c0)
q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x8720), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x89e0), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
mstore(add(Q_EVAL_SET_MPTR, 0x20), q_eval_set_0)
mstore(add(Q_EVAL_SET_MPTR, 0x40), q_eval_set_1)
```

For four commitments and two rotations, `rolledPC` prints (eight stores before the first `let`)

```
// q_eval_set[3]: 4 commitment(s) (rolled, m>=4)
// stage per-(commit, rotation) eval source addresses
mstore(0xa320, 0x8540)
mstore(0xa340, 0x85e0)
…
let q_eval_set_0 := mload(0x8540)
let q_eval_set_1 := mload(0x85e0)
let pow_p := add(X1_POWERS_MPTR, 0x20)
let eval_p := add(0xa320, 0x40)
for { let i := 1 } lt(i, 0x4) { i := add(i, 1) } {
    let pow := mload(pow_p)
    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)
    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(mload(add(eval_p, 0x20))), pow, r), r)
    pow_p := add(pow_p, 0x20)
    eval_p := add(eval_p, 0x40)
}
mstore(add(Q_EVAL_SET_MPTR, 0xa0), q_eval_set_0)
mstore(add(Q_EVAL_SET_MPTR, 0xc0), q_eval_set_1)
```

In words, both forms compute, for each rotation `k` of the set, `Σ_i x1^i · e_{i,k} mod r`, where
`e_{i,k}` is the claimed value of commitment `i` at rotation `k` and `x1^i` is the stored power
(its low 128 bits when truncated).

| Slot | Use | Meaning |
| --- | --- | --- |
| `data`, the evaluations | read | the claimed values `e_{i,k}` |
| `data` from `X1_POWERS_MPTR` | read | the powers of `x1` |
| `ptr s`, the fixed table of the set | written, then read (loop form only) | the addresses of the
  `e_{i,k}`, commitment after commitment |
| `data` from `Q_EVAL_SET_MPTR` | written, one word per rotation, from word `evalOff s` | the sums |

**The table of addresses.** The loop reads `mload(mload(eval_p))`: the inner load gives an address
the check must know. The table is therefore a fixed table of the layout (`Midfall.Ir.Layout.tabs`,
`OpeningSchedule.tabs`), one per set, all at the same bytes: a store into it is accepted only if it
stores the table's value, the inner load is annotated with that value, and the outer load is an
ordinary read of `data`. Loop invariant: before iteration `i` (commitment `i + 1`), sum `k` is
`Σ_{j ≤ i} x1^j · e_{j,k}`, `pow_p` points at power `i + 1` and `eval_p` at entry `(i + 1) · n` of
the table, `n` being the number of rotations.

## Main statements
* `rolledPC_eq`: the loop form with its loop body as `rollBodyPC` (`rfl`), for the proofs.

## Proof strategy
`rfl`.

## Assumptions
`OpeningSchedule.wf`: every commitment has one evaluation per rotation of its set. Rust loops over
the first commitment's evaluations (`n_rot`, `mod.rs:1049`); here it is the number of rotations.

## Not covered
* Evaluations in calldata, which would force the straight-line form (`mod.rs:728-731`): see `Plan`.
* More than eight point sets: `Midfall.Ir.MainMap.table` names eight tables, so the check rejects a
  ninth set printed with a loop. The builder and the text have no such limit.

## References
Rust `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1010-1157` ("Block 3"); deployed contract
lines 2837–3018. SPEC §8; PLAN §3 decision 62.
-/
set_option autoImplicit false

namespace Midfall.Ir

namespace OpeningSchedule

variable (S : OpeningSchedule)

/-- `q_eval_set_k`: the sum at rotation `k` of the set. -/
abbrev qName (k : Nat) : String := idxName "q_eval_set_" k

/-- The sums start from the first commitment's evaluations, whose power is 1
    (`mod.rs:1077-1079`, `:1133-1135`). -/
def seedPC (P : OpeningSet) : List PCode :=
  P.firstEvals.zipIdx.map fun (e, k) => .letE (qName k) (S.evalLd e)

/-- The sums are stored after those of the sets before (`mod.rs:1122-1127`, `:1146-1151`). -/
def persistPC (s : Nat) (P : OpeningSet) : List PCode :=
  (List.range P.rots.length).map fun k => S.winSt .qEvalSet (S.evalOff s + k) (pv (qName k))

/-- `q_eval_set_k := addmod(q_eval_set_k, mulmod(e, pow, r), r)`: the evaluation `e`, scaled by
    `pow`, goes into sum `k`. -/
def addEvalPC (k : Nat) (e pow : PExpr) : PCode :=
  .assign (qName k) (.op3 .addmod (pv (qName k)) (pmulmod e pow (pv "r")) (pv "r"))

/-- **The straight-line form** (`mod.rs:1128-1152`). -/
def unrolledPC (s : Nat) (P : OpeningSet) : List PCode :=
  withPre (Comments.Opening.evalSet s P.coms.length) (S.seedPC P) ++
  ((P.coms.zipIdx.drop 1).flatMap fun (c, i) => c.evals.zipIdx.map fun (e, k) =>
    addEvalPC k (S.evalLd e) (S.winLd .x1Powers i)) ++
  S.persistPC s P

/-- The table: `mstore(entry, address)`, one per evaluation (`mod.rs:1063-1073`). -/
def stagePC (s : Nat) (P : OpeningSet) : List PCode :=
  P.refs.zipIdx.map fun (e, j) => .store (pm (S.scratch + 32 * j)) (evalTab s) j (S.evalAdr e)

/-- **The loop form** (`mod.rs:1053-1127`). Iteration `i` treats commitment `i + 1`: its evaluations
    are the entries `(i + 1) · n + k` of the table. -/
def rolledPC (s : Nat) (P : OpeningSet) : List PCode :=
  let m := P.coms.length
  let n := P.rots.length
  let T := S.tab P
  -- the read of entry `j` of the table at address `a`, and of the evaluation it points to
  let viaTab (a : PExpr) (j : Nat) : PExpr :=
    .load (.rom .word a (T.getD j 0)) .data (dataIx S.challengeMptr (T.getD j 0))
  withPre (Comments.Opening.evalSetRolled s m) (S.stagePC s P) ++
  S.seedPC P ++
  [.letE "pow_p" (S.winA .x1Powers 1),
   .letE "eval_p" (padd (pm S.scratch) (pm (32 * n))),
   .forN (m - 1) [.letE "i" (pd 1)] (.op2 .lt (pv "i") (pm m))
     (fun _ => [.assign "i" (padd (pv "i") (pd 1))])
     (fun i => [.letE "pow" (.load (pv "pow_p") .data (S.ix .x1Powers + (i + 1)))] ++
       ((List.range n).map fun k =>
         addEvalPC k (viaTab (if k = 0 then pv "eval_p" else padd (pv "eval_p") (pm (32 * k)))
           ((i + 1) * n + k)) (pv "pow")) ++
       [.assign "pow_p" (padd (pv "pow_p") (pm 32)),
        .assign "eval_p" (padd (pv "eval_p") (pm (32 * n)))])
     .line] ++
  S.persistPC s P

/-- **The body of the loop form's loop** at iteration `i`, which treats commitment `i + 1`: its
    power of `x1`, one addition per rotation through entry `(i + 1) · n + k` of the table, and
    the steps of the two cursors. It is the body of `rolledPC` (`rolledPC_eq`). -/
def rollBodyPC (P : OpeningSet) (i : Nat) : List PCode :=
  [.letE "pow" (.load (pv "pow_p") .data (S.ix .x1Powers + (i + 1)))] ++
    ((List.range P.rots.length).map fun k => addEvalPC k
      (.load (.rom .word (if k = 0 then pv "eval_p" else padd (pv "eval_p") (pm (32 * k)))
        ((S.tab P).getD ((i + 1) * P.rots.length + k) 0)) .data
        (dataIx S.challengeMptr ((S.tab P).getD ((i + 1) * P.rots.length + k) 0))) (pv "pow")) ++
    [.assign "pow_p" (padd (pv "pow_p") (pm 32)),
     .assign "eval_p" (padd (pv "eval_p") (pm (32 * P.rots.length)))]

/-- **The loop form, with its loop body named**: the table, the first sums, the two cursors, the
    loop over the other commitments with the body `rollBodyPC`, and the stores of the sums. -/
theorem rolledPC_eq (s : Nat) (P : OpeningSet) : S.rolledPC s P =
    withPre (Comments.Opening.evalSetRolled s P.coms.length) (S.stagePC s P) ++ S.seedPC P ++
    [.letE "pow_p" (S.winA .x1Powers 1),
     .letE "eval_p" (padd (pm S.scratch) (pm (32 * P.rots.length))),
     .forN (P.coms.length - 1) [.letE "i" (pd 1)] (.op2 .lt (pv "i") (pm P.coms.length))
       (fun _ => [.assign "i" (padd (pv "i") (pd 1))]) (S.rollBodyPC P) .line] ++
    S.persistPC s P := rfl

/-- **The sub-block of the `s`-th point set** (`mod.rs:1032-1156`). -/
def evalSetPC (s : Nat) (P : OpeningSet) : List PCode :=
  if P.rolled then S.rolledPC s P else S.unrolledPC s P

end OpeningSchedule

end Midfall.Ir
