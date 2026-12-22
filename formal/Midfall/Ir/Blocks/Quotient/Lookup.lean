import Midfall.Ir.Blocks.Quotient.Emit

/-!
# Midfall.Ir.Blocks.Quotient.Lookup: the native body of the lookup argument

## Purpose
The interpreter's opcode `native_lookup` (0x1f) runs generated Yul that evaluates the identities of
all the lookup arguments and folds them into the main accumulator, in the order of the Rust
verifier. This file writes that Yul. Layer 2 (`Ir`) of SPEC §5.3.

A lookup says, in its logarithmic-derivative form (LogUp), that every input row is a row of the
table. Its inputs are cut into chunks; chunk `c` has a helper polynomial `h_c`. With `f_i` the
`i`-th input of a chunk compressed by θ, `t` the table compressed by θ, `m` the multiplicities,
`Z` the accumulator and `s` the selector, the identities are, in this order:

1. `(l_0 + l_last) · Z(x) = 0`;
2. for each chunk: `h_c · Π (f_i + β) - Σ_i Π_{j≠i} (f_j + β) = 0`;
3. `(1 - l_last - l_blind) · ((Z(ωx) - Z(x) - s · Σ_c h_c) · (t + β) + m) = 0`.

The sum in 2 needs no inverse: with the products of the factors before and after `i` in two tables,
its term `i` is one multiplication.

## Main definitions
* `LookupPlan`: one lookup argument; `maxParallel`: the widest chunk of all.
* `sharedBase`, `sharedPrefixPC`: the inputs of a chunk that differ in one word only.
* `inputsPC`: the table of `f_i + β`; `productsPC`: the product, its two tables, the sum.
* `lkBoundaryPC`, `lkChunkPC`, `lkAccPC`: identities 1, 2 and 3. `lookupPC`: one lookup.
* `lookupBodyPC`: **the body**.

## Slots
The tables stand in the interpreter's stack; `M` is the largest number of inputs in a chunk:

| Slot | Holds |
| --- | --- |
| `stack[0 … M-1]` | `f_i + β` |
| `stack[M … 2M-1]` | the product of the factors before `i` |
| `stack[2M … 3M-1]` | the product of the factors after `i` |
| `numer[0]` | the main accumulator: read, and written once per identity |

## Emitted Yul
Identity 2 of a chunk of one input, a query of `a_0`:

    {
    let a_0 := mload(0x34e0)
    let var0 := addmod(mulmod(0, q_lookup_theta, r), a_0, r)
    let q_lookup_eval := addmod(mulmod(mload(0x36a0), addmod(var0, q_lookup_beta, r), r),
                                sub(r, 1), r)
    mstore(0x3d00, mulmod(mload(0x3d00), y, r))
    mstore(0x3d00, addmod(mload(0x3d00), q_lookup_eval, r))
    }

(one line per statement in the real text). A chunk of `k ≥ 2` inputs fills the tables and runs four
loops of `k` or `k - 1` iterations. Like the permutation body, the text has one indentation for all
lines (`Midfall.Gen.printFlat`).

## Loop invariants
For a chunk of `k` inputs with `g_i = f_i + β`:
* product: before iteration `i`, `q_lookup_product = Π_{j<i} g_j`;
* prefix: before index `i`, `stack[M + j] = Π_{l<j} g_l` for `j < i`;
* suffix, downwards: before index `i`, `stack[2M + j] = Π_{l>j} g_l` for `i ≤ j < k`;
* sum: before iteration `i`, `q_lookup_sum = Σ_{j<i} Π_{l≠j} g_l`.

## Main statements
None (definitions only). As for the permutation body, the test evaluates `natAccB`.

## Proof strategy
Not applicable.

## Assumptions
A lookup has as many helper evaluations as chunks: Rust pairs them with `zip`, which drops what is
left over on either side, and so does this builder.

## Not covered
The trace render (`trace = true`).

## References
Rust `proofs/solidity-verifier/src/lowering/quotient.rs` lines 1307–1332, 1542–1755
(`structured_lookup_loop_block`); `src/lowering/quotient_numerator/yul_emit.rs` lines 119–183
(`lookup_shared_prefix_f_plus_beta`); template `QuotientNumeratorBlock.yul` lines 1093–1095.
Deployed lines 1976–2147. The Reference: `proofs/src/plonk/logup.rs`.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- **One lookup argument**, as `structured_lookup_loop_block` reads it from the constraint system
    and `data.lookup_evals` (`quotient.rs:1577-1579`). -/
structure LookupPlan where
  /-- `m_eval`: the multiplicities at `x`. -/
  m : EvalWord
  /-- `h_evals`: the helper polynomials at `x`, one per chunk. -/
  hs : List EvalWord
  /-- `z_eval`: the accumulator at `x`. -/
  z : EvalWord
  /-- `z_next_eval`: the accumulator at `ωx`. -/
  zNext : EvalWord
  /-- `chunked.input_expression_chunks()`: the chunks, each a list of inputs, each a list of
      expressions, one per column of the table. -/
  chunks : List (List (List NExpr))
  /-- `chunked.table_expressions()`. -/
  table : List NExpr
  /-- `chunked.selector_expression()`. -/
  selector : NExpr
  /-- The number of its first identity among all (for `Folding.weighted`). -/
  first : Nat := 0
  deriving Repr

/-- **The largest number of inputs in a chunk**, over all lookups; 1 if there is no chunk
    (`structured_lookup_max_parallel`, `quotient.rs:1307-1326`). -/
def maxParallel (ls : List LookupPlan) : Nat :=
  match ls.flatMap fun l => l.chunks.map List.length with
  | [] => 1
  | k :: ks => ks.foldl max k

/-- The words of the scratch the body uses (`structured_lookup_scratch_words`,
    `quotient.rs:1329-1332`). -/
def lookupScratchWords (ls : List LookupPlan) : Nat := 3 * maxParallel ls

section
variable (P : NativePlan)

/-- **The address of the first input's last word, when the inputs of a chunk share a prefix**: at
    least three inputs, all alike but for their last expression, those last expressions being
    queries in consecutive words of memory (`yul_emit.rs:132-157`). -/
def sharedBase (inputs : List (List NExpr)) : Option Nat := do
  let first ← inputs.head?
  let n := first.length - 1
  guard (3 ≤ inputs.length ∧ n ≠ 0)
  guard (inputs.all fun es => es.length == first.length && es.take n == first.take n)
  let base ← first.getLast?.bind NExpr.addr?
  guard ((List.range inputs.length).all fun i =>
    (inputs[i]?.bind (·.getLast?)).bind NExpr.addr? == some (base + 32 * i))
  return base

/-- The code of the lines of a scope. -/
def Names.code (n : Names) : List PCode := P.steps n.lines

/-- **`f_i + β` for inputs with a shared prefix**: the prefix is compressed once, times θ, and a
    loop adds each input's last word, `mload(base + 32·i)` (`yul_emit.rs:159-182`). -/
def sharedPrefixPC (inputs : List (List NExpr)) (base : Nat) : List PCode :=
  let v := compress P.pow5 "q_lookup_theta" ((inputs.headD []).dropLast) none {}
  let u := v.2.fresh (.mul · (.nm v.1) "q_lookup_theta")
  let k := inputs.length
  let r := pv "r"
  u.2.code P ++
    [cloopPC k "q_lookup_shared_i" (pd k) fun i =>
       [.letE "q_lookup_shared_off" (.op2 .shl (pd 5) (pv "q_lookup_shared_i")),
        .letE "q_lookup_shared_tail" (.load (padd (pm base) (pv "q_lookup_shared_off")) "data"
          (dataIx P.dataBase (base + 32 * i))),
        .letE "q_lookup_shared_compressed"
          (.op3 .addmod (pv u.1) (pv "q_lookup_shared_tail") r),
        .store (padd (pv "q_lookup_f") (pv "q_lookup_shared_off")) "stack" i
          (.op3 .addmod (pv "q_lookup_shared_compressed") (pv "q_lookup_beta") r)]]

/-- **`f_i + β` input by input**, from input `i` on: the lines that the input adds to those before
    it (`n`), then the store. -/
def inputListPC : (i : Nat) → List (List NExpr) → Names → List PCode
  | _, [], _ => []
  | i, es :: rest, n =>
      let v := compress P.pow5 "q_lookup_theta" es none n
      P.steps (v.2.lines.drop n.lines.length) ++
        .store (padd (pv "q_lookup_f") (pm (32 * i))) "stack" i
          (.op3 .addmod (pv v.1) (pv "q_lookup_beta") (pv "r")) :: inputListPC (i + 1) rest v.2

/-- **The table of `f_i + β`** of a chunk: by the shared prefix if there is one, else input by input
    (`quotient.rs:1629-1650`). The inputs of a chunk share their variables. -/
def inputsPC (inputs : List (List NExpr)) : List PCode :=
  match sharedBase inputs with
  | some base => sharedPrefixPC P inputs base
  | none => inputListPC P 0 inputs {}

/-- `q_lookup_<t> + 32·i`, for a table's variable and an index variable. -/
def lkAt (t i : String) : PExpr := padd (pv t) (.op2 .shl (pd 5) (pv i))

/-- **From the table of factors to the product and the sum of products without one factor**, for a
    chunk of `k ≥ 2` inputs (`quotient.rs:1652-1699`); `M` is the size of a table. -/
def productsPC (M k : Nat) : List PCode :=
  let r := pv "r"
  let f (i : String) (n : Nat) : PExpr := .load (lkAt "q_lookup_f" i) "stack" n
  let pre (i : String) (n : Nat) : PExpr := .load (lkAt "q_lookup_prefix" i) "stack" (M + n)
  let suf (i : String) (n : Nat) : PExpr := .load (lkAt "q_lookup_suffix" i) "stack" (2 * M + n)
  [.letE "q_lookup_product" (pd 1),
   cloopPC k "q_lookup_prod_i" (pd k) fun n =>
     [.assign "q_lookup_product" (pmulmod (pv "q_lookup_product") (f "q_lookup_prod_i" n) r)],
   .store (pv "q_lookup_prefix") "stack" M (pd 1),
   .forN (k - 1) [.letE "q_lookup_pref_i" (pd 1)] (.op2 .lt (pv "q_lookup_pref_i") (pd k))
     (fun _ => [.assign "q_lookup_pref_i" (padd (pv "q_lookup_pref_i") (pd 1))])
     (fun n =>
       [.letE "q_lookup_pref_prev" (.op2 .sub (pv "q_lookup_pref_i") (pd 1)),
        .store (lkAt "q_lookup_prefix" "q_lookup_pref_i") "stack" (M + (n + 1))
          (pmulmod (pre "q_lookup_pref_prev" n) (f "q_lookup_pref_prev" n) r)]) .line,
   .store (padd (pv "q_lookup_suffix") (pm (32 * (k - 1)))) "stack" (2 * M + (k - 1)) (pd 1),
   .forN (k - 1) [.letE "q_lookup_suf_i" (.op2 .sub (pd k) (pd 1))]
     (.op2 .gt (pv "q_lookup_suf_i") (pd 0))
     (fun _ => [.assign "q_lookup_suf_i" (.op2 .sub (pv "q_lookup_suf_i") (pd 1))])
     (fun n =>
       [.letE "q_lookup_suf_prev" (.op2 .sub (pv "q_lookup_suf_i") (pd 1)),
        .store (lkAt "q_lookup_suffix" "q_lookup_suf_prev") "stack" (2 * M + (k - 2 - n))
          (pmulmod (suf "q_lookup_suf_i" (k - 1 - n)) (f "q_lookup_suf_i" (k - 1 - n)) r)]) .line,
   .letE "q_lookup_sum" (pd 0),
   cloopPC k "q_lookup_sum_i" (pd k) fun n =>
     [.assign "q_lookup_sum" (.op3 .addmod (pv "q_lookup_sum")
       (pmulmod (pre "q_lookup_sum_i" n) (suf "q_lookup_sum_i" n) r) r)]]

/-- **Identity 1**, the boundary (`quotient.rs:1583-1590`). -/
def lkBoundaryPC (l : LookupPlan) : PCode :=
  .block (.letE "q_lookup_eval" (pmulmod (pv "q_lookup_lsum") (l.z.loadPE P.dataBase) (pv "r")) ::
    foldPC P ⟨l.first, none⟩ "q_lookup_eval")

/-- **Identity 2** for one chunk with helper evaluation `h` (`quotient.rs:1592-1706`): 0 for an
    empty chunk; `h · (f + β) - 1` for one input; else through the tables. `j` is the number of the
    identity. -/
def lkChunkPC (M : Nat) (inputs : List (List NExpr)) (h : EvalWord) (j : Nat) : PCode :=
  let r := pv "r"
  let h' := h.loadPE P.dataBase
  let body := match inputs with
    | [] => [.letE "q_lookup_eval" (pd 0)]
    | [f] =>
        let v := compress P.pow5 "q_lookup_theta" f none {}
        v.2.code P ++ [.letE "q_lookup_eval" (.op3 .addmod
          (pmulmod h' (.op3 .addmod (pv v.1) (pv "q_lookup_beta") r) r) (.op2 .sub r (pd 1)) r)]
    | _ =>
        inputsPC P inputs ++ productsPC M inputs.length ++
        [.letE "q_lookup_eval" (.op3 .addmod (pmulmod h' (pv "q_lookup_product") r)
          (.op2 .sub r (pv "q_lookup_sum")) r)]
  .block (body ++ foldPC P ⟨j, none⟩ "q_lookup_eval")

/-- **Identity 3**, the accumulator's step (`quotient.rs:1708-1748`): the sum of the helpers, the
    selector, the compressed table, then the identity. -/
def lkAccPC (l : LookupPlan) : PCode :=
  let r := pv "r"
  let d := P.dataBase
  let (sumLines, sumH) : List PCode × PExpr := match l.hs with
    | [] => ([], pd 0)
    | h :: hs =>
        (.letE "q_lookup_sum_h" (h.loadPE d) :: hs.map fun h' =>
          .assign "q_lookup_sum_h" (.op3 .addmod (pv "q_lookup_sum_h") (h'.loadPE d) r),
         pv "q_lookup_sum_h")
  let sel := (l.selector.eval P.pow5).emit {}
  let tab := compress P.pow5 "q_lookup_theta" l.table none sel.2
  .block (sumLines ++ tab.2.code P ++
    [.letE "q_lookup_s_sum_h" (pmulmod (pv sel.1) sumH r),
     .letE "q_lookup_diff" (.op3 .addmod (l.zNext.loadPE d)
       (.op2 .sub r (.op3 .addmod (l.z.loadPE d) (pv "q_lookup_s_sum_h") r)) r),
     .letE "q_lookup_t_beta" (.op3 .addmod (pv tab.1) (pv "q_lookup_beta") r),
     .letE "q_lookup_core" (.op3 .addmod (pmulmod (pv "q_lookup_diff") (pv "q_lookup_t_beta") r)
       (l.m.loadPE d) r),
     .letE "q_lookup_eval" (pmulmod (pv "q_lookup_active") (pv "q_lookup_core") r)] ++
    foldPC P ⟨l.first + 1 + (l.chunks.zip l.hs).length, none⟩ "q_lookup_eval")

/-- **One lookup**: its identities in order, in one block (`quotient.rs:1577-1751`). -/
def lookupPC (M : Nat) (l : LookupPlan) : PCode :=
  .block (lkBoundaryPC P l ::
    (l.chunks.zip l.hs).zipIdx.map (fun c => lkChunkPC P M c.1.1 c.1.2 (l.first + 1 + c.2)) ++
    [lkAccPC P l])

/-- **The constants of the body**: the tables' addresses, the Lagrange values and what is computed
    from them once, β and θ (`quotient.rs:1555-1575`). -/
def lookupHeadPC (M : Nat) : List PCode :=
  let r := pv "r"
  [.letE "q_lookup_f" (pm P.stack),
   .letE "q_lookup_prefix" (pm (P.stack + 32 * M)),
   .letE "q_lookup_suffix" (pm (P.stack + 32 * (2 * M))),
   .letE "q_lookup_l0" (P.named "L_0_MPTR" P.l0),
   .letE "q_lookup_llast" (P.named "L_LAST_MPTR" P.lLast),
   .letE "q_lookup_lblind" (P.named "L_BLIND_MPTR" P.lBlind),
   .letE "q_lookup_lsum" (.op3 .addmod (pv "q_lookup_l0") (pv "q_lookup_llast") r),
   .letE "q_lookup_active" (.op3 .addmod (pd 1)
     (.op2 .sub r (.op3 .addmod (pv "q_lookup_llast") (pv "q_lookup_lblind") r)) r),
   .letE "q_lookup_beta" (P.named "BETA_MPTR" P.beta),
   .letE "q_lookup_theta" (P.named "THETA_MPTR" P.theta)]

/-- **The lookup body** (`structured_lookup_loop_block`, `quotient.rs:1542-1755`): one block;
    nothing for a circuit without lookups. -/
def lookupBodyPC (ls : List LookupPlan) : List PCode :=
  if ls.isEmpty then [] else
  let M := maxParallel ls
  [.block (lookupHeadPC P M ++ ls.map (lookupPC P M))]

end

end Midfall.Ir.Qvm
