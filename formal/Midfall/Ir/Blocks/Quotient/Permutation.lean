import Midfall.Ir.Blocks.Quotient.Emit

/-!
# Midfall.Ir.Blocks.Quotient.Permutation: the native body of the permutation argument

## Purpose
The interpreter's opcode `native_permutation` (0x19) runs generated Yul that evaluates all the
identities of the permutation argument in one go and folds them into the main accumulator, in the
order of the Rust verifier. This file writes that Yul. Layer 2 (`Ir`) of SPEC §5.3.

With `z_s` the grand product of set `s`, `v_j` the value of column `j` and `σ_j` its permutation
evaluation, `m` sets of `chunk` columns each, the identities are, in this order:

1. `l_0 · (1 - z_0(x)) = 0`;
2. `l_last · (z_{m-1}(x)² - z_{m-1}(x)) = 0`;
3. for `s = 1 … m-1`: `l_0 · (z_s(x) - z_{s-1}(ω^last · x)) = 0`;
4. for each set `s`: `(1 - l_last - l_blind) · (z_s(ωx) · Π (v_j + β σ_j + γ) - z_s(x) · Π (v_j +
   β δ^j x + γ)) = 0`, the products over the set's columns.

The body first copies the evaluations into tables, so that the products can be loops.

## Main definitions
* `PermPlan`: the permutation argument's circuit data.
* `CopyEntry`, `runLength`, `copyRunPC`, `copyRunsPC`: tables filled from memory, a run of evenly
  spaced sources by a loop.
* `permHeadPC`, `permTablesPC`, `permBoundaryPC`, `permContPC`, `permSetsPC`: the body's parts.
* `permBodyPC`: **the body**.

## Slots
The tables stand in the interpreter's stack, `n` the number of columns, `m` of sets:

| Slot | Holds |
| --- | --- |
| `stack[0 … n-1]` | the columns' values `v_j` |
| `stack[n … 2n-1]` | `σ_j` |
| `stack[2n … 2n+m-1]` | `z_s(x)` |
| `stack[2n+m … 2n+2m-1]` | `z_s(ωx)` |
| `stack[2n+2m … 2n+3m-2]` | `z_s(ω^last x)`, for every set but the last |
| `stack[2n+3m-1]` | `β δ^(chunk·s) x`, the first column's factor of the current set |
| `numer[0]` | the main accumulator: read, and written once per identity |

## Emitted Yul
A table filled by a loop, and a single entry:

    mstore(add(q_perm_vals, 0x0), mload(0x8a40))
    {
    for { let q_perm_val_load_i := 0 } lt(q_perm_val_load_i, 5) { … } {
    let q_perm_val_load_dst_off := shl(5, q_perm_val_load_i)
    let q_perm_val_load_src_off := q_perm_val_load_dst_off
    mstore(add(add(q_perm_vals, 0x20), q_perm_val_load_dst_off), mload(add(0x8540, …)))
    }
    }

Rust writes these lines without indentation; the template indents them all alike. The builder's
value is the nested code; `Midfall.Gen.printFlat` prints it that way.

## Loop invariants
* Continuity: before iteration `s`, identities 1, 2 and 3 for sets below `s` are folded.
* Sets: before iteration `s`, those and identity 4 for sets below `s` are folded, and
  `stack[2n+3m-1] = β δ^(chunk·s) x`.
* Columns: before column `j` of set `s`, `q_perm_left` and `q_perm_right` are the two products over
  the set's columns below `j`, times `z_s(ωx)` and `z_s(x)`, and `q_perm_delta_pow = β δ^j x`.

## Main statements
None (definitions only). What the interpreter's theorem asks of this body is decided, for a concrete
plan, by `Midfall.Proofs.Coverage.Qvm.natAccB`; the test evaluates it for the deployed plan.

## Proof strategy
Not applicable.

## Assumptions
`PermPlan` describes a real argument: as many `σ` evaluations as columns, `m` sets with
`m = ⌈n / chunk⌉`, and a last-row evaluation for every set but the last. Then every iteration
prints the same text, which the loops need (only iteration 0 is printed).

## Not covered
* The trace render (`trace = true`).
* `copyRunsPC` drops one test of the Rust helper: that the next entry is stored in the next word.
  Every caller passes consecutive entries (`idx * 0x20`), so the parameter here is a plain list.

## References
Rust `proofs/solidity-verifier/src/lowering/quotient.rs` lines 1057–1140
(`push_mstore_mload_literal_runs`), 1358–1534 (`structured_permutation_loop_block`); template
`QuotientNumeratorBlock.yul` lines 1068–1070. Deployed lines 1861–1955. The Reference:
`Midfall/Reference/Exec/Permutation.lean`.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- **The permutation argument of a circuit**, as `structured_permutation_loop_block` reads it from
    `meta` and `data`. -/
structure PermPlan where
  /-- The value of each column at `x`, in the order of Rust `meta.permutation_columns`
      (`quotient.rs:1399-1401`, through `eval_at`, `yul_emit.rs:830-852`); `none` for a simple
      selector, printed `0x1`. -/
  vals : List (Option EvalWord)
  /-- The permutation evaluation of each column (`data.permutation_evals`,
      `quotient.rs:1402-1406`). -/
  sigmas : List EvalWord
  /-- Each set's product at `x`, at `ωx`, and at `ω^last x` for all sets but the last
      (`data.permutation_z_evals`, `quotient.rs:1426-1433`). -/
  zs : List (EvalWord × EvalWord × Option EvalWord)
  /-- Rust `meta.permutation_chunk_len` (`quotient.rs:1372`): the columns of a set. -/
  chunk : Nat
  /-- Rust `Fq::DELTA` (`vm/mod.rs:3591-3593`): the generator of the columns' cosets. -/
  delta : Nat
  /-- The number of its first identity among all (for `Folding.weighted`). -/
  first : Nat := 0
  deriving Repr

/-- δ to the power of the set's size (`quotient.rs:1379-1380`), the step from a set to the next. -/
def PermPlan.deltaChunk (p : PermPlan) : Nat :=
  (List.range p.chunk).foldl (fun a _ => a * p.delta % frMod) 1

/-! ### Tables -/

/-- An entry of a table: the word it is copied from, or `none` for the literal `0x1`. -/
abbrev CopyEntry := Option EvalWord

/-- The entry's source address when it is printed as a number (`yul_mload_literal_expr`,
    `vm/mod.rs:3697-3704`). -/
def CopyEntry.addr? : CopyEntry → Option Nat
  | some (.at a) => some a
  | _ => none

/-- The entry's value. -/
def CopyEntry.valPE (d : Nat) : CopyEntry → PExpr
  | some w => w.loadPE d
  | none => pm 1

/-- **How many entries, from the first, are at the addresses `src`, `src + stride`, …**
    (the `while` of `quotient.rs:1097-1108`). -/
def runLength (stride : Nat) : Nat → List CopyEntry → Nat
  | _, [] => 0
  | src, e :: es => if e.addr? = some src then 1 + runLength stride (src + stride) es else 0

/-- **The loop that copies `n` evenly spaced words** to `dst + 32·k …`, a table whose word `k` is
    `stack[k0 + k]` (`quotient.rs:1116-1137`). `pfx` starts the names of the loop's variables. The
    source of iteration `i` is `src + i·stride`. -/
def copyRunPC (d : Nat) (dst : String) (k0 k : Nat) (pfx : String) (src stride n : Nat) : PCode :=
  let i := pfx ++ "_i"
  let dOff := pfx ++ "_dst_off"
  let sOff := pfx ++ "_src_off"
  .block [cloopPC n i (pd n) fun j =>
    [.letE dOff (.op2 .shl (pd 5) (pv i)),
     .letE sOff (if stride = 0x20 then pv dOff else .op2 .mul (pv i) (pm stride)),
     .store (padd (padd (pv dst) (pm (32 * k))) (pv dOff)) "stack" (k0 + k + j)
       (.load (padd (pm src) (pv sOff)) "data" (dataIx d (src + j * stride)))]]

/-- **A table filled from memory** (`push_mstore_mload_literal_runs`, `quotient.rs:1057-1140`):
    entry `k` of `es` goes to `dst + 32·k`, which is `stack[k0 + k]`. Three or more entries
    whose sources are numbers with the same positive distance become a loop; any other entry is
    one `mstore`.
    `fuel` bounds the recursion (the list's length is enough). -/
def copyRunsPC (d : Nat) (dst : String) (k0 : Nat) (pfx : String) :
    (fuel k : Nat) → List CopyEntry → List PCode
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, k, e :: es =>
      let one := PCode.store (padd (pv dst) (pm (32 * k))) "stack" (k0 + k) (e.valPE d)
      match e.addr?, es.head?.bind CopyEntry.addr? with
      | some a, some b =>
          let n := if a < b then runLength (b - a) a (e :: es) else 1
          if n < 3 then one :: copyRunsPC d dst k0 pfx fuel (k + 1) es
          else copyRunPC d dst k0 k pfx a (b - a) n ::
            copyRunsPC d dst k0 pfx fuel (k + n) (es.drop (n - 1))
      | _, _ => one :: copyRunsPC d dst k0 pfx fuel (k + 1) es

/-! ### The body -/

section
variable (P : NativePlan) (p : PermPlan)

/-- The number of columns (`num_cols`, `quotient.rs:1370`). -/
def PermPlan.n : Nat := p.vals.length
/-- The number of sets (`num_sets`, `quotient.rs:1371`). -/
def PermPlan.m : Nat := p.zs.length

/-- The first word of the table `z_s(x)` in the scratch (`z_cur_mptr`). -/
def PermPlan.kCur : Nat := 2 * p.n
/-- The first word of the table `z_s(ωx)` (`z_next_mptr`). -/
def PermPlan.kNext : Nat := p.kCur + p.m
/-- The first word of the table `z_s(ω^last x)` (`z_last_mptr`). -/
def PermPlan.kLast : Nat := p.kNext + p.m
/-- The word that holds the current set's `β δ^(chunk·s) x` (`delta_base_mptr`). -/
def PermPlan.kDelta : Nat := p.kLast + (p.m - 1)
/-- The words of the scratch the body uses (`structured_permutation_scratch_words`,
    `quotient.rs:1289-1304`). -/
def PermPlan.scratchWords : Nat := p.kDelta + 1

/-- **The constants**: δ, the tables' addresses, the sizes (`quotient.rs:1372-1395`). -/
def permHeadPC : List PCode :=
  let at' (k : Nat) := pm (P.stack + 32 * k)
  [.letE "delta" (pm p.delta),
   .letE "q_perm_vals" (at' 0),
   .letE "q_perm_sigmas" (at' p.n),
   .letE "q_perm_z_cur" (at' p.kCur),
   .letE "q_perm_z_next" (at' p.kNext),
   .letE "q_perm_z_last" (at' p.kLast),
   .letE "q_perm_delta_base_ptr" (at' p.kDelta),
   .letE "q_perm_num_cols" (pd p.n),
   .letE "q_perm_num_sets" (pd p.m),
   .letE "q_perm_chunk_len" (pd p.chunk),
   .letE "q_perm_delta_chunk" (pm p.deltaChunk)]

/-- **The five tables** (`quotient.rs:1397-1451`). -/
def permTablesPC : List PCode :=
  let table (dst : String) (k0 : Nat) (pfx : String) (es : List CopyEntry) :=
    copyRunsPC P.dataBase dst k0 pfx es.length 0 es
  table "q_perm_vals" 0 "q_perm_val_load" p.vals ++
  table "q_perm_sigmas" p.n "q_perm_sigma_load" (p.sigmas.map some) ++
  table "q_perm_z_cur" p.kCur "q_perm_z_cur_load" (p.zs.map fun z => some z.1) ++
  table "q_perm_z_next" p.kNext "q_perm_z_next_load" (p.zs.map fun z => some z.2.1) ++
  table "q_perm_z_last" p.kLast "q_perm_z_last_load" (p.zs.filterMap fun z => z.2.2.map some)

/-- **Identities 1 and 2**: the first set starts at 1, the last ends at 0 or 1
    (`quotient.rs:1459-1475`). -/
def permBoundaryPC : List PCode :=
  let r := pv "r"
  [.letE "q_perm_eval" (pd 0),
   .assign "q_perm_eval" (pmulmod (P.named "L_0_MPTR" P.l0)
     (.op3 .addmod (pd 1) (.op2 .sub r (.load (pv "q_perm_z_cur") "stack" p.kCur)) r) r)] ++
  foldPC P ⟨p.first, none⟩ "q_perm_eval" ++
  [.letE "q_perm_zn" (.load (padd (pv "q_perm_z_cur") (pm (32 * (p.m - 1)))) "stack"
     (p.kCur + (p.m - 1))),
   .assign "q_perm_eval" (pmulmod (P.named "L_LAST_MPTR" P.lLast)
     (.op3 .addmod (pmulmod (pv "q_perm_zn") (pv "q_perm_zn") r) (.op2 .sub r (pv "q_perm_zn")) r)
     r)] ++
  foldPC P ⟨p.first + 1, none⟩ "q_perm_eval"

/-- The word `base + 32·i` for a table's variable `base` and an index expression: `add(base,
    shl(5, i))`. -/
def tabAt (base : String) (i : PExpr) : PExpr := padd (pv base) (.op2 .shl (pd 5) i)

/-- **Identity 3**: each set continues the one before it; printed only when there is more than one
    set (`quotient.rs:1477-1492`). Iteration `t` treats set `t + 1`. -/
def permContPC : List PCode :=
  if p.m ≤ 1 then [] else
  let i := pv "q_perm_i"
  [.forN (p.m - 1) [.letE "q_perm_i" (pd 1)] (.op2 .lt i (pd p.m))
    (fun _ => [.assign "q_perm_i" (padd i (pd 1))])
    (fun t =>
      [.letE "q_perm_cur" (.load (tabAt "q_perm_z_cur" i) "stack" (p.kCur + (t + 1))),
       .letE "q_perm_prev" (.load (tabAt "q_perm_z_last" (.op2 .sub i (pd 1))) "stack"
         (p.kLast + t)),
       .assign "q_perm_eval" (pmulmod (P.named "L_0_MPTR" P.l0)
         (.op3 .addmod (pv "q_perm_cur") (.op2 .sub (pv "r") (pv "q_perm_prev")) (pv "r"))
         (pv "r"))] ++
      foldPC P ⟨p.first + 1, some ("q_perm_i", t + 1)⟩ "q_perm_eval") .line]

/-- **One column of a set**: the two products, each times the column's factor, and the next power of
    δ (`quotient.rs:1509-1520`). `j` is the column. -/
def permColPC (j : Nat) : List PCode :=
  let r := pv "r"
  let gamma := P.named "GAMMA_MPTR" P.gamma
  [.letE "q_perm_off" (.op2 .shl (pd 5) (pv "q_perm_j")),
   .letE "q_perm_v" (.load (padd (pv "q_perm_vals") (pv "q_perm_off")) "stack" j),
   .letE "q_perm_s" (.load (padd (pv "q_perm_sigmas") (pv "q_perm_off")) "stack" (p.n + j)),
   .assign "q_perm_left" (pmulmod (pv "q_perm_left")
     (.op3 .addmod (.op3 .addmod (pv "q_perm_v")
       (pmulmod (P.named "BETA_MPTR" P.beta) (pv "q_perm_s") r) r) gamma r) r),
   .assign "q_perm_right" (pmulmod (pv "q_perm_right")
     (.op3 .addmod (.op3 .addmod (pv "q_perm_v") (pv "q_perm_delta_pow") r) gamma r) r),
   .assign "q_perm_delta_pow" (pmulmod (pv "q_perm_delta_pow") (pv "delta") r)]

/-- **Identity 4**, a loop over the sets around a loop over the set's columns
    (`quotient.rs:1494-1530`). The last set may have fewer columns than `chunk`: the `if` cuts its
    range, and the inner loop runs once per column of the set. -/
def permSetsPC : List PCode :=
  let r := pv "r"
  let base := pv "q_perm_delta_base_ptr"
  let old := PExpr.load base "stack" p.kDelta
  [.store base "stack" p.kDelta
     (pmulmod (P.named "BETA_MPTR" P.beta) (P.named "X_MPTR" P.x) r),
   cloopPC p.m "q_perm_set" (pd p.m) fun s =>
     let lo := s * p.chunk
     [.letE "q_perm_start" (.op2 .mul (pv "q_perm_set") (pv "q_perm_chunk_len")),
      .letE "q_perm_end" (padd (pv "q_perm_start") (pv "q_perm_chunk_len")),
      .ifNZ (.op2 .gt (pv "q_perm_end") (pv "q_perm_num_cols"))
        [.assign "q_perm_end" (pv "q_perm_num_cols")] true,
      .letE "q_perm_left" (.load (tabAt "q_perm_z_next" (pv "q_perm_set")) "stack" (p.kNext + s)),
      .letE "q_perm_right" (.load (tabAt "q_perm_z_cur" (pv "q_perm_set")) "stack" (p.kCur + s)),
      .letE "q_perm_delta_pow" old,
      .forN (min (lo + p.chunk) p.n - lo) [.letE "q_perm_j" (pv "q_perm_start")]
        (.op2 .lt (pv "q_perm_j") (pv "q_perm_end"))
        (fun _ => [.assign "q_perm_j" (padd (pv "q_perm_j") (pd 1))])
        (fun t => permColPC P p (lo + t)) .line,
      .assign "q_perm_eval" (pmulmod
        (.op3 .addmod (pd 1) (.op2 .sub r (.op3 .addmod (P.named "L_LAST_MPTR" P.lLast)
          (P.named "L_BLIND_MPTR" P.lBlind) r)) r)
        (.op3 .addmod (pv "q_perm_left") (.op2 .sub r (pv "q_perm_right")) r) r)] ++
     foldPC P ⟨p.first + 1 + p.m, some ("q_perm_set", s)⟩ "q_perm_eval" ++
     [.store base "stack" p.kDelta (pmulmod old (pv "q_perm_delta_chunk") r)]]

/-- **The permutation body** (`structured_permutation_loop_block`, `quotient.rs:1358-1534`): one
    block; nothing for a circuit without a permutation argument. -/
def permBodyPC : List PCode :=
  if p.m = 0 then [] else
  [.block (permHeadPC P p ++ permTablesPC P p ++ permBoundaryPC P p ++ permContPC P p ++
    permSetsPC P p)]

end

end Midfall.Ir.Qvm
