import Midfall.Reference.Common.Curve
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Circuit
import Midfall.Reference.Exec.Domain
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Query
import Midfall.Reference.Exec.Transcript

/-!
# Midfall.Reference.Exec.Permutation: the verifier side of the permutation argument

## Purpose
Ports the verifier path of the permutation (copy-constraint) argument: all of
`proofs/src/plonk/permutation/verifier.rs` and the verifier-reachable part of
`proofs/src/plonk/permutation.rs`. It is part of the Reference layer, the Rust verifier
written as Lean functions (docs/SPEC.md §2.3, §3). `Exec/VerifyingKey.lean` imports it for
the key's `permutation` field; `Exec/Verifier.lean` for the reads, the queries and the
identities, and for the `i32` helpers of the instance-evaluation window. `Exec/Logup.lean`
and `Exec/Trash.lean` import it too.

Two choices shape the file:
1. The types live in the namespace `Permutation`. Rust has `permutation::VerifyingKey` and
   `plonk::VerifyingKey`, two types with one name; the namespace separates them in Lean.
2. The functions take the parts of the verifying key they read (`vk.domain`,
   `vk.cs.blinding_factors()`, `vk.cs_degree`, `vk.cs.permutation`), not the key itself:
   `Exec/VerifyingKey.lean` imports this file, so this file cannot import it. Each docstring
   says which part replaces `vk`; `Exec/Verifier.lean` passes them from the key.

## Main definitions
* `Permutation.Committed`, `CommonEvaluated`, `SetEvaluated`, `Evaluated`, `VerifyingKey`:
  the product commitments; the evaluations of the sigma polynomials; the three evaluations
  of one product polynomial; the pair; the sigma commitments
  (`permutation/verifier.rs:12-24`, `permutation.rs:93-97`, `:179-184`).
* `wrapI32`, `asI32`, `negI32`: Rust's `usize as i32` cast and wrapping `i32` negation.
* `readProductCommitments`: one commitment per chunk of `cs_degree - 2` columns
  (`permutation/verifier.rs:26-62`).
* `VerifyingKey.evaluate`: one scalar per sigma commitment (`permutation/verifier.rs:64-91`).
* `Committed.evaluate`: `3k - 1` scalars for `k` sets (`permutation/verifier.rs:93-142`).
* `Evaluated.queries`, `CommonEvaluated.queries`: the openings
  (`permutation/verifier.rs:144-198`).
* `expressions`: the first-set, last-set, cross-set and grand-product identities
  (`permutation.rs:186-282`).
* `Cell`, `PermutationAssembly`: a cycle decomposition of the copy constraints; used by no
  definition in the tree (see the docstring of `PermutationAssembly`).

## Main statements
None (definitions, and known-answer checks run by `#guard`).

## Proof strategy
Not applicable.

## Assumptions
`delta` (Rust's `F::DELTA`) is a parameter of `expressions`, supplied from
`VerifierEnv.delta`; nothing here ties it to Rust's value (docs/port-audit.md F3;
docs/PLAN.md §3, decision 23). Integer overflow is modelled with release-build wrapping
(docs/port-audit.md F8). The trace hooks under the `solidity-verifier-trace` feature are not
ported; they only record values.

## References
docs/SPEC.md §2.3, §3. Rust: `proofs/src/plonk/permutation/verifier.rs:1-198`,
`proofs/src/plonk/permutation.rs:30-282`; call sites `proofs/src/plonk/verifier.rs:179`,
`:414`, `:418`, `:624`, `:645` and `proofs/src/plonk/mod.rs:553-566`. docs/port-audit.md,
review table of `Exec/Permutation.lean` (all "same"; F3, F8, F12f). Port conventions R1 to
R10: module docstring of `Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- A cell of the trace: (column, row). -/
structure Cell where
  column : Column
  row : Nat

/-- A model of the copy constraints after Rust's keygen `Assembly`
    (proofs/src/plonk/permutation/keygen.rs), as a cycle decomposition of the cells. It is
    not a port of a Rust type and no definition in the tree uses it; it was written for a
    circuit-relation file that has been removed (docs/port-audit.md, "Settled after the
    audit"). -/
structure PermutationAssembly {F : Type} (cs : ConstraintSystem F) (k : Nat) where
  /-- Equivalence classes of cells under the copy constraints: each cycle is a
      list of cells that must carry equal values. -/
  cycles : Array (Array Cell)
  /-- sigma mappings, as the verifier reads them from the VK commitments. -/
  sigmaCommitments : Array Column

namespace Permutation

/-- rust: proofs/src/plonk/permutation/verifier.rs:12-15 (`struct Committed<F,
    CS> { permutation_product_commitments: Vec<CS::Commitment> }`).

    The Rust carries `F` too, but only through the
    `CS: PolynomialCommitmentScheme<F>` parameter - no field has type `F`. The
    port drops that phantom and keeps the commitment type, which for KZG is `G₁`. -/
structure Committed (G₁ : Type) where
  permutationProductCommitments : Array G₁

/-- rust: proofs/src/plonk/permutation/verifier.rs:17-19 (`struct
    CommonEvaluated<F> { permutation_evals: Vec<F> }`). This is what
    plonk/verifier.rs:414 binds to `permutations_common`. -/
structure CommonEvaluated (F : Type) where
  permutationEvals : Array F

/-- rust: proofs/src/plonk/permutation.rs:179-184 (`struct Evaluated<F>`), the
    three openings of one permutation product polynomial.

    Forced departure from R2: the Rust has two types called `Evaluated` on this path,
    `permutation::Evaluated` (here) and `permutation::verifier::Evaluated` (below), and
    both would be `Permutation.Evaluated` in Lean. The verifier's type keeps the bare name,
    because that is the type the verifier trace stores; this one is named for the field it
    is collected into (`sets`). -/
structure SetEvaluated (F : Type) where
  permutationProductEval : F
  permutationProductNextEval : F
  /-- `None` for the last set only; see `Committed.evaluate`, which is the only
      way the reference builds one. -/
  permutationProductLastEval : Option F

/-- rust: proofs/src/plonk/permutation/verifier.rs:21-24 (`struct Evaluated<F,
    CS> { coms: Committed<F, CS>, sets: Vec<permutation::Evaluated<F>> }`). The
    `coms` field is private in Rust and read only by `queries` (:161, :167,
    :177); it is a field here because the port has no `impl` blocks to hide it
    behind. -/
structure Evaluated (F G₁ : Type) where
  coms : Committed G₁
  sets : Array (SetEvaluated F)

/-- rust: proofs/src/plonk/permutation.rs:93-97 (`struct VerifyingKey<F, CS> {
    commitments: Vec<CS::Commitment> }`), the sigma commitments of one
    permutation argument, one per column, not per set. Reached as the
    `permutation` field of `plonk::VerifyingKey` (plonk/mod.rs:64) and read by
    `VerifyingKey.evaluate` and `CommonEvaluated.queries`. -/
structure VerifyingKey (G₁ : Type) where
  commitments : Array G₁

/-- `Vec[i]` in Rust, where an out-of-bounds index is a panic (rule R4). Lean's
    `xs[i]` panics too, which rule R10 does not allow in Exec, so every indexed
    read on this path goes through here and reports the Rust site. -/
def atIndex {α : Type} (xs : Array α) (i : Nat) (site : String) : Except Fault α :=
  match xs[i]? with
  | some x => .ok x
  | none => .error (Fault.panic site)

/-- rust: the `usize as i32` cast inside `Rotation(-((blinding_factors + 1) as
    i32))` at permutation/verifier.rs:152. A Rust `as` cast from `usize` to
    `i32` keeps the low 32 bits and reinterprets them signed: it is neither
    saturating nor lossless: `2^31` becomes `-2^31`, and `2^32 + 5` becomes
    `5`. `Nat` cannot express that, so the truncation is emulated (rule R5: emulated
    where it can occur; `blinding_factors()` allows values up to `i32::MAX`,
    circuit.rs:2509-2511, so `blinding_factors + 1` can be `2^31`). Also used by
    `Verifier.readAlgebra` for the instance-evaluation window (docs/port-audit.md F8). -/
def wrapI32 (x : Int) : Int :=
  let m := x % 4294967296
  if m < 2147483648 then m else m - 4294967296

/-- rust: the same cast, applied to a `usize`. -/
def asI32 (n : Nat) : Int := wrapI32 (Int.ofNat n)

/-- rust: the unary `-` at permutation/verifier.rs:152. Negating `i32::MIN`
    overflows: a release build wraps it back to `i32::MIN`; a debug or test build
    panics. The port follows the release build, which is a wrap of the mathematical
    negation (docs/port-audit.md F8 records that the reference profile is not
    settled). -/
def negI32 (x : Int) : Int := wrapI32 (-x)

/-- `Vec::chunks(k).count()`, i.e. `ceil(len / k)` for `k > 0`. `chunks(0)`
    panics in Rust; every caller here checks the divisor first. -/
def numChunksOf (len chunkLen : Nat) : Nat := divCeil len chunkLen

/-- `slice::chunks(k)[i]`: the i-th chunk, truncated to whatever is left. -/
def chunkOf {α : Type} (xs : Array α) (i chunkLen : Nat) : List α :=
  (xs.toList.drop (i * chunkLen)).take chunkLen

/-- rust: proofs/src/plonk/permutation/verifier.rs:27-61
    (`Argument::read_product_commitments`), called at plonk/verifier.rs:179.

    `chunk_len = vk.cs_degree - 2` (:41) is a `usize` subtraction and
    `Vec::chunks` panics on a zero chunk length (:45). Neither can fire for a
    constraint system the Rust built: `ConstraintSystem::degree` is at least
    `permutation::Argument::required_degree`, the constant 3 at permutation.rs:78,
    so `chunk_len >= 1`. A hand-built key can have `cs_degree` 1 or 2; at 2 Rust
    panics in `chunks(0)`, so the panic is kept as a `Fault` (rule R4). `cs_degree = 1`
    differs: in a release build `1 - 2` wraps to `usize::MAX` and yields one chunk for a
    non-empty column list (in a debug build it panics), where `Nat` saturates to 0 and
    the port reports the `chunks(0)` panic. Recorded, not emulated (rule R5).

    `.map(|_| transcript.read())` at :46 discards the chunk contents: the
    verifier reads one product commitment per chunk of columns, not one per
    column. -/
def readProductCommitments {G₁ : Type} (perm : PermutationArgument) (csDegree : Nat)
    (h : Hashable G₁) : TranscriptM (Committed G₁) := do
  -- verifier.rs:41
  let chunkLen := csDegree - 2
  -- verifier.rs:45
  unless chunkLen > 0 do
    throw (Fault.panic "proofs/src/plonk/permutation/verifier.rs:45")
  -- verifier.rs:43-47
  let n := numChunksOf perm.columns.size chunkLen
  let permutationProductCommitments ← tmReadN h n
  return { permutationProductCommitments }

/-- rust: proofs/src/plonk/permutation/verifier.rs:64-90
    (`permutation::VerifyingKey::evaluate`), the call plonk/verifier.rs:414
    binds to `permutations_common`.

    One scalar is read per commitment in the key: the number of sigma
    polynomials fixes how many permutation evaluations at `x` the proof carries.
    The Rust reads them as `F` (inferred from `CommonEvaluated<F>`); here that is
    `Fr p`, which is why this def is generic in `p` while the type it reads from is
    generic only in the commitment type. -/
def VerifyingKey.evaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : VerifyingKey G₁) : TranscriptM (CommonEvaluated (Fr p)) := do
  let permutationEvals ← tmReadN hashableFr vk.commitments.size
  return { permutationEvals }

/-- rust: proofs/src/plonk/permutation/verifier.rs:93-141 (`Committed::evaluate`),
    called at plonk/verifier.rs:418.

    `while iter.next().is_some()` walks an iterator over the product commitments and
    discards each element, so it runs exactly `k` times, and `iter.len() > 0` at :121 is
    the count after that advance. So the third eval is read for every set except the
    last, and the last set's `permutation_product_last_eval` is `None`, which makes the two
    `unwrap()`s downstream (verifier.rs:178 and permutation.rs:225) unreachable for
    anything this function built. Total reads: `3k - 1` for `k >= 1`, and `0` for
    `k = 0` (the loop body never runs, so an argument with no product commitments
    contributes no evals at all). -/
def Committed.evaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Committed G₁) : TranscriptM (Evaluated (Fr p) G₁) := do
  let k := coms.permutationProductCommitments.size
  let mut sets : Array (SetEvaluated (Fr p)) := #[]
  for i in List.range k do
    -- verifier.rs:109
    let permutationProductEval ← tmRead hashableFr
    -- verifier.rs:115
    let permutationProductNextEval ← tmRead hashableFr
    -- verifier.rs:121-131: `iter.len()` is `k - i - 1` once `next()` has run
    let permutationProductLastEval ←
      if i < k - 1 then do
        let e ← tmRead hashableFr
        pure (some e)
      else
        pure none
    sets := sets.push { permutationProductEval, permutationProductNextEval,
                        permutationProductLastEval }
  return { coms, sets }

/-- rust: proofs/src/plonk/permutation/verifier.rs:144-182 (`Evaluated::queries`),
    reached at plonk/verifier.rs:624.

    The Rust reads two things off `vk`: `vk.cs.blinding_factors()` (:150) and
    `vk.domain` (:151-152). Both are parameters here (module docstring, choice 2).
    `blinding_factors` is already a `Nat`: `ConstraintSystem.blindingFactors` in
    Exec/Circuit carries the `i32::MAX` panic at circuit.rs:2509-2511, and this def does
    not repeat it.

    At :152 the rotation is `-((blinding_factors + 1) as i32)`, a truncating cast
    followed by a wrapping negation. At the largest value `blinding_factors()` allows,
    `2^31 - 1`, the cast gives `i32::MIN` and the negation wraps back to `i32::MIN` (a
    debug build panics instead), so the rotation is `-2^31` and `rotate_omega` computes
    `omega_inv^(2^31)` without panicking. A bound on rotations would have to cover this
    site as well as verifier.rs:367 (docs/port-audit.md F8, F9).

    The order is the Rust chain order and it is not the index order: the
    `omega^last`-point queries come from `.enumerate().rev().skip(1)` (:173),
    which reverses before dropping, so the indices are `k-2, k-3, ..., 0`,
    descending, and never the last set (whose `last_eval` is `None`). -/
def Evaluated.queries {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (ev : Evaluated (Fr p) G₁) (domain : EvaluationDomain (Fr p))
    (blindingFactors : Nat) (x : Fr p) (proof : Nat := 0) :
    Except Fault (Array (VerifierQuery (Fr p) G₁)) := do
  -- verifier.rs:150-152
  let xNext := domain.rotateOmega x Rotation.next
  let xLast := domain.rotateOmega x
    (Rotation.value (negI32 (asI32 (blindingFactors + 1))))
  let coms := ev.coms.permutationProductCommitments
  -- verifier.rs:155-170: per set, in order, the opening at x and the opening at
  -- omega*x, both against the same product commitment.
  let head ← (List.zip (List.range ev.sets.size) ev.sets.toList).mapM fun (i, set) => do
    let c ← atIndex coms i "proofs/src/plonk/permutation/verifier.rs:161"
    let c' ← atIndex coms i "proofs/src/plonk/permutation/verifier.rs:167"
    return [ VerifierQuery.new x CommitmentLabel.noLabel (.permProduct proof i)
               c set.permutationProductEval,
             VerifierQuery.new xNext CommitmentLabel.noLabel (.permProduct proof i)
               c' set.permutationProductNextEval ]
  -- verifier.rs:172-181
  let tail ← ((List.range ev.sets.size).reverse.drop 1).mapM fun i => do
    let set ← atIndex ev.sets i "proofs/src/plonk/permutation/verifier.rs:173"
    let c ← atIndex coms i "proofs/src/plonk/permutation/verifier.rs:177"
    match set.permutationProductLastEval with
    | none => .error (Fault.panic "proofs/src/plonk/permutation/verifier.rs:178")
    | some e => return [VerifierQuery.new xLast CommitmentLabel.noLabel (.permProduct proof i) c e]
  return ((List.flatten head).toArray ++ (List.flatten tail).toArray)

/-- rust: proofs/src/plonk/permutation/verifier.rs:185-198
    (`CommonEvaluated::queries`), reached at plonk/verifier.rs:645, the only
    place the sigma commitments are opened, each labelled
    `CommitmentLabel::Permutation(i)`.

    `vkey.commitments.iter().zip(self.permutation_evals.iter())` truncates to the
    shorter input (rule R3), so a VK carrying more sigma commitments than the
    proof has evaluations for contributes no query for the extras rather than
    failing. The two are equal in length for anything `VerifyingKey::evaluate`
    produced, which is the only way the reference builds a `CommonEvaluated`. -/
def CommonEvaluated.queries {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (common : CommonEvaluated (Fr p)) (vkey : VerifyingKey G₁) (x : Fr p) :
    Array (VerifierQuery (Fr p) G₁) :=
  let pairs := List.zip vkey.commitments.toList common.permutationEvals.toList
  ((List.zip (List.range pairs.length) pairs).map
    fun (i, (commitment, eval)) =>
      VerifierQuery.new x (CommitmentLabel.permutation i) (.sigma i) commitment eval).toArray

/-- rust: proofs/src/plonk/permutation.rs:244-253 and :264-273, the same
    `match column.column_type()` closure body, written twice in the Rust.

    `get_any_query_index` panics for a query the constraint system never collected
    (circuit.rs:2074, :2084, :2094, ported in Exec/Circuit) and the following
    slice index panics when the index is past the end of the evaluation vector;
    both are `Fault.panic` sites (rule R4). The site string names the permutation.rs
    line, which is where the Rust would report it from. `right` says which of the two
    closures is meant: `false` for the left product (:244-253), `true` for the right one
    (:264-273). It changes the name of the line and nothing else. -/
def columnEval {p : ℕ} [Fact (Nat.Prime p)] (cs : ConstraintSystem (Fr p)) (col : Column)
    (adviceEvals fixedEvals instanceEvals : Array (Fr p)) (right : Bool := false) :
    Except Fault (Fr p) := do
  let idx ← cs.getAnyQueryIndex col Rotation.cur
  match col.columnType with
  | .advice _ => atIndex adviceEvals idx (if right
      then "proofs/src/plonk/permutation.rs:266" else "proofs/src/plonk/permutation.rs:246")
  | .fixed => atIndex fixedEvals idx (if right
      then "proofs/src/plonk/permutation.rs:269" else "proofs/src/plonk/permutation.rs:249")
  | .instance => atIndex instanceEvals idx (if right
      then "proofs/src/plonk/permutation.rs:272" else "proofs/src/plonk/permutation.rs:252")

/-- rust: proofs/src/plonk/permutation.rs:187-282 (`permutation::expressions`),
    the grand-product identities, reached from `partially_evaluate_identities` at
    plonk/mod.rs:553.

    The Rust takes `vk` and `p` (`p` is `&vk.cs.permutation`, the same object
    twice) and reads `vk.cs_degree`, `vk.cs.permutation` and
    `vk.cs.get_any_query_index`. The port takes the constraint system and
    `cs_degree` (module docstring, choice 2).

    `delta` is `F::DELTA` (:262, :276), the generator of the `t`-order
    multiplicative subgroup (`ff::PrimeField::DELTA`, ff-0.13.1/src/lib.rs:350).
    `Exec/Arith.FieldConsts` carries `zeta` but not `delta`, so the constant is a
    parameter here; `Verifier.partiallyEvaluateIdentities` passes its own `delta`
    argument, which `Exec/Native.lean` supplies as `VerifierEnv.delta`
    (docs/port-audit.md F3).

    Four chains, in the Rust's order, which matters because the identities are
    combined in this order:
      1. `l_0 * (1 - z_0)` on the first set only (:206-209)
      2. `l_last * (z_l^2 - z_l)` on the last set only (:212-215)
      3. `l_0 * (z_i - z'_{i-1}(omega^last))` for every set but the first (:218-229)
      4. the per-set grand product (:235-281)
    1 and 2 come before 3: a one-set argument emits
    `[l_0*(1-z), (z^2-z)*l_last, grand]`, not `[l_0*(1-z), grand, ...]`.

    Two details of evaluation order (rule R3):
      * the left product is built from
        `columns.iter().map(..).zip(permutation_evals.iter())` (:242-255), so on
        the left `get_any_query_index` runs for at most
        `min(columns, permutation_evals)` columns. The right-hand loop (:264-274)
        then looks up every column of the chunk anyway, so a missing query panics
        in both; zipping first only decides which site panics first, not whether
        one does.
      * `current_delta` starts at `beta * x * delta^(chunk_index * chunk_len)` and
        is multiplied by `delta` after each factor (:261-276), so the i-th column
        of the chunk uses `delta^(chunk_index * chunk_len + i)`.

    And one truncation that is not a panic: the outer
    `sets.zip(columns.chunks).zip(permutation_evals.chunks).enumerate()` (:236-240)
    stops at the shortest of the three, so a mismatch between the number of sets,
    the number of column chunks and the number of permutation-eval chunks drops whole
    identities rather than failing. -/
def expressions {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) (csDegree : Nat)
    (sets : Array (SetEvaluated (Fr p))) (common : CommonEvaluated (Fr p))
    (adviceEvals fixedEvals instanceEvals : Array (Fr p))
    (l0 lLast lBlind beta gamma x delta : Fr p) :
    Except Fault (Array (Fr p)) := do
  -- permutation.rs:202
  let chunkLen := csDegree - 2
  -- permutation.rs:237 (`p.columns.chunks(chunk_len)`)
  unless chunkLen > 0 do
    throw (Fault.panic "proofs/src/plonk/permutation.rs:237")
  let columns := cs.permutation.columns
  -- permutation.rs:206-209
  let first := match sets[0]? with
    | some s => [l0 * (1 - s.permutationProductEval)]
    | none => []
  -- permutation.rs:212-215
  let last := match sets.toList.reverse.head? with
    | some s =>
        [((s.permutationProductEval * s.permutationProductEval) - s.permutationProductEval) * lLast]
    | none => []
  -- permutation.rs:218-229: `skip(1).zip(iter)` pairs z_{i+1} with z_i, so the
  -- `unwrap()` at :225 is on the *previous* set's last eval.
  let middle ← (List.zip (sets.toList.drop 1) sets.toList).mapM fun (set, lastSet) =>
    match lastSet.permutationProductLastEval with
    | none => .error (Fault.panic "proofs/src/plonk/permutation.rs:225")
    | some prevLast => .ok ((set.permutationProductEval - prevLast) * l0)
  -- permutation.rs:235-281
  let n := min sets.size (min (numChunksOf columns.size chunkLen)
                              (numChunksOf common.permutationEvals.size chunkLen))
  let products ← (List.range n).mapM fun chunkIndex => do
    let set ← atIndex sets chunkIndex "proofs/src/plonk/permutation.rs:240"
    let cols := chunkOf columns chunkIndex chunkLen
    let permEvals := chunkOf common.permutationEvals chunkIndex chunkLen
    -- the left product: zip first, look up second (see the doc note above)
    let mut left := set.permutationProductNextEval
    for (col, permEval) in List.zip cols permEvals do
      let eval ← columnEval cs col adviceEvals fixedEvals instanceEvals (right := false)
      left := left * (eval + beta * permEval + gamma)
    -- the right product: every column of the chunk, with the delta ladder
    let mut right := set.permutationProductEval
    let mut currentDelta := (beta * x) * powVartime delta (chunkIndex * chunkLen)
    for col in cols do
      let eval ← columnEval cs col adviceEvals fixedEvals instanceEvals (right := true)
      right := right * (eval + currentDelta + gamma)
      currentDelta := currentDelta * delta
    return (left - right) * (1 - (lLast + lBlind))
  return (first ++ last ++ middle ++ products).toArray

/-! rust: proofs/src/plonk/permutation.rs:39-41 (`Argument::new`) and :81-85
    (`Argument::add_column`) are not verifier-reachable: the only call sites are
    plonk/circuit.rs:1825 (`ConstraintSystem::new`) and :1889 (inside
    `ConstraintSystem::enable_equality`), which are circuit construction; the verifying
    key is taken as given. `Argument::get_columns` (:88-90) is called by the dev tooling
    (proofs/src/dev/mod.rs:1064, :1089; dev/cost_model.rs:397) and by the generator
    (solidity-verifier/src/lowering/protocol/mod.rs:333), not by the verifier; Exec/Circuit
    ports it as `PermutationArgument.getColumns`. -/

/-! rust: proofs/src/plonk/permutation.rs:105-113 (`VerifyingKey::write`),
    :115-127 (`VerifyingKey::read`) and :129-134 (`bytes_length`) are not
    verifier-reachable: the only call sites are plonk/mod.rs:105
    (`plonk::VerifyingKey::write`), :185 (`plonk::VerifyingKey::read_from_cs`) and :220
    (`plonk::VerifyingKey::bytes_length`), the key's own binary serialisation. The port
    takes the verifying key as a value rather than parsing its bytes. All three are generic
    over `SerdeFormat` and `CS::Commitment: ProcessedSerdeObject`, the binary point
    encoding, which the port models as `G1Codec` with no `SerdeFormat` switch. -/

/-! rust: the `#[cfg(feature = "solidity-verifier-trace")]` blocks in
    permutation/verifier.rs are not ported. The feature is `proofs/Cargo.toml:119`
    (`solidity-verifier-trace = []`); it is not one of the flags `Exec/Features.lean`
    carries under rule R8, and each block is a call to `plonk::solidity_trace::record_*`,
    which only logs a value the surrounding code already has. Dropping them changes no
    value, no error class and no transcript byte: the absorbs happen inside
    `transcript.read()`, not in the trace hooks (docs/port-audit.md, "Rust on the verifier
    path with no Lean counterpart"). -/

/-! rust: proofs/src/plonk/permutation.rs:137-178 (`ProvingKey` and its `read`,
    `write`, `bytes_length`) and the whole of permutation/{prover,keygen}.rs are prover
    and keygen code and not ported. `compute_polys_and_cosets` is reached only from
    `permutation::ProvingKey::read` (permutation.rs:155, called at plonk/mod.rs:426) and
    from permutation/keygen.rs. -/

/-! ## Known-answer checks

    Hand-computed over `Fr 17`, in the style of Exec/Circuit.lean. The commitment
    type is instantiated at `Nat` with `hashableU32` so the transcript reads are 4
    bytes wide and the checks stay executable without a curve; the scalar reads
    use the real `hashableFr`. -/

section Kats

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- `n` fixed columns; `read_product_commitments` only counts the column list, it
    never inspects it. -/
def permCols (n : Nat) : PermutationArgument :=
  { columns := ((List.range n).map fun i =>
      { index := i, columnType := Any.fixed }).toArray }

/-- `n` bytes-wide little-endian scalars concatenated, as a proof buffer. -/
def bytesOf (vals : List Nat) (w : Nat) : Bytes :=
  vals.foldl (fun acc v => ByteArray.append acc (natToBytesLE v w)) Bytes.empty

/-- A constraint system with one registered fixed query, column 0 at `cur`, and
    one permutation column: the smallest shape `expressions` can evaluate. -/
def permKatCs : ConstraintSystem (Fr 17) :=
  { ConstraintSystem.default with
    numFixedColumns := 1
    fixedQueries := #[({ index := 0, columnType := Any.fixed }, Rotation.cur)]
    permutation := permCols 1 }

/-- `read_product_commitments` reads one commitment per *chunk*, not per column:
    7 columns at `cs_degree` 5 is `ceil(7/3) = 3` reads, and the 12-byte buffer is
    exactly consumed. At `cs_degree` 3 the chunk length is 1, so 7 reads are needed
    and a 12-byte buffer runs out (`UnexpectedEof`). At `cs_degree` 2 the chunk
    length is 0 and the reference panics in `Vec::chunks`. -/
def readProductCommitments_kats_ok : Bool :=
  let buf := bytesOf [1, 2, 3] 4
  match (readProductCommitments (permCols 7) 5 hashableU32).run
      (Transcript.initFromBytes buf) with
  | .ok (c, t) =>
      c.permutationProductCommitments.toList == [1, 2, 3] && t.pos == 12 &&
      (match (readProductCommitments (permCols 7) 3 hashableU32).run
          (Transcript.initFromBytes buf) with
       | .error (Fault.error (Error.transcript IoErrorKind.unexpectedEof)) => true
       | _ => false) &&
      (match (readProductCommitments (permCols 7) 2 hashableU32).run
          (Transcript.initFromBytes buf) with
       | .error (Fault.panic "proofs/src/plonk/permutation/verifier.rs:45") => true
       | _ => false)
  | .error _ => false

/-- `Committed::evaluate` reads `3k - 1` scalars: for `k = 2`, five of them, and
    the *last* set is the one whose `last_eval` is `None`. With `k = 0` it reads
    nothing at all. -/
def committedEvaluate_kats_ok : Bool :=
  let coms : Committed Nat := { permutationProductCommitments := #[10, 20] }
  match (coms.evaluate (p := 17)).run
      (Transcript.initFromBytes (bytesOf [1, 2, 3, 4, 5] 32)) with
  | .ok (ev, t) =>
      ev.sets.size == 2 && t.pos == 5 * 32 &&
      (ev.sets.map fun s => s.permutationProductEval.val) == #[1, 4] &&
      (ev.sets.map fun s => s.permutationProductNextEval.val) == #[2, 5] &&
      (ev.sets.map fun s => (s.permutationProductLastEval.map fun v => v.val)).toList
        == [some 3, none] &&
      (match (({ permutationProductCommitments := #[] } : Committed Nat)).evaluate
          (p := 17) |>.run (Transcript.initFromBytes Bytes.empty) with
       | .ok (e, t') => e.sets.size == 0 && t'.pos == 0
       | .error _ => false)
  | .error _ => false

/-- `Evaluated.queries` on two sets: four queries at `x` and `omega*x`, then the
    single `omega^last` query for set 0 only - descending, and never the last set.
    Over the `ZMod 17` domain (`omega = 13`, `omega_inv = 4`) with `x = 5`:
    `x_next = 5*13 = 14`, and with `blinding_factors = 1` the rotation is `-2`, so
    `x_last = 5*4^2 = 80 = 12`. -/
def queries_kats_ok : Bool :=
  let sets : Array (SetEvaluated (Fr 17)) :=
    #[ { permutationProductEval := 1, permutationProductNextEval := 2,
         permutationProductLastEval := some 3 },
       { permutationProductEval := 4, permutationProductNextEval := 5,
         permutationProductLastEval := none } ]
  let ev : Evaluated (Fr 17) Nat :=
    { coms := { permutationProductCommitments := #[10, 20] }, sets }
  match EvaluationDomain.new (F := Fr 17) fc17 1 2 with
  | .error _ => false
  | .ok d => match ev.queries (p := 17) d 1 5 with
    | .error _ => false
    | .ok qs =>
        qs.size == 5 &&
        (qs.map fun q => q.point.val) == #[5, 14, 5, 14, 12] &&
        (qs.map fun q => q.eval.val) == #[1, 2, 4, 5, 3] &&
        (qs.map fun q => match q.commitment with
          | .onePiece _ c => c
          | .linear _ _ _ => 0).toList == [10, 10, 20, 20, 10] &&
        (qs.map fun q => match q.commitmentLabel with
          | .noLabel => true
          | _ => false).all id &&
        -- a third set whose `last_eval` is `None` reaches the unwrap at :178.
        -- The tail walks the sets in *descending* index order, so set 1 - the
        -- middle one, whose last_eval is None - is what trips it. The commitment
        -- vector has to grow too, or the head loop trips the index check at :161
        -- first, which is itself worth knowing.
        (match ({ coms := { permutationProductCommitments := #[10, 20, 30] },
                  sets := sets.push { permutationProductEval := 6,
                                      permutationProductNextEval := 7,
                                      permutationProductLastEval := none } }
                : Evaluated (Fr 17) Nat).queries (p := 17) d 1 5 with
         | .error (Fault.panic "proofs/src/plonk/permutation/verifier.rs:178") => true
         | _ => false) &&
        -- Two sets but three commitments: nothing trips, because the loop walks
        -- the *sets* and simply never reaches coms[2]. The extra commitment is
        -- dropped silently - the mirror image of the truncation above.
        (match ({ coms := { permutationProductCommitments := #[10, 20, 30] },
                  sets } : Evaluated (Fr 17) Nat).queries (p := 17) d 1 5 with
         | .ok qs => qs.size == 5
         | .error _ => false)

/-- The rotation is built through `as i32` and a wrapping negation, so
    `blinding_factors + 1 = 2^31` casts to `-2^31`, whose negation wraps to `-2^31`
    again, and `2^32 + 5` casts to `5`. -/
def asI32_kats_ok : Bool :=
  asI32 5 == 5 && asI32 2147483647 == 2147483647 &&
  asI32 2147483648 == -2147483648 && asI32 4294967296 == 0 &&
  asI32 4294967301 == 5 && negI32 (-2147483648) == -2147483648 &&
  negI32 5 == -5 && negI32 2147483647 == -2147483647

/-- `CommonEvaluated.queries`: one query per (commitment, eval) pair, labelled
    `Permutation(i)`, and the zip truncates - three commitments with two evals
    gives two queries, not three. -/
def commonQueries_kats_ok : Bool :=
  let common : CommonEvaluated (Fr 17) := { permutationEvals := #[7, 8] }
  let vkey : VerifyingKey Nat := { commitments := #[100, 200, 300] }
  let qs := common.queries (p := 17) vkey 13
  qs.size == 2 &&
  (qs.map fun q => match q.commitmentLabel with
    | .permutation 0 => true
    | .permutation 1 => true
    | _ => false).all id &&
  (qs.map fun q => q.eval.val) == #[7, 8] &&
  (qs.map fun q => q.point.val) == #[13, 13] &&
  (qs.map fun q => match q.commitment with
    | .onePiece _ c => c
    | .linear _ _ _ => 0) == #[100, 200]

/-- One fixed column, one set, one permutation eval, over `Fr 17`:
    `chunk_len = 5 - 2 = 3`, so the single column chunk holds the one column.
      1. `l_0 * (1 - z)` = `2 * (1 - 2)` = `-2` = `15`
      2. `(z^2 - z) * l_last` = `(4 - 2) * 5` = `10`
      3. no cross-set term (one set)
      4. left  = `z_next * (f + beta*s + gamma)` = `3 * (9 + 35 + 11)` = `3 * 55`;
         `55 = 4 mod 17`, so `12`
         right = `z * (f + beta*x*delta^0 + gamma)`; `beta*x = 65 = 14`, so the
         factor is `9 + 14 + 11 = 34 = 0` and right is `0`
         `(left - right) * (1 - (l_last + l_blind))` = `12 * (1 - 12)` =
         `12 * 6` = `72` = `4`
    and the emitted order is `[1, 2, 4]` - the last-set constraint comes second. -/
def expressions_kats_ok : Bool :=
  let sets : Array (SetEvaluated (Fr 17)) :=
    #[{ permutationProductEval := 2, permutationProductNextEval := 3,
        permutationProductLastEval := none }]
  let common : CommonEvaluated (Fr 17) := { permutationEvals := #[7] }
  match expressions (p := 17) permKatCs 5 sets common #[] #[9] #[] 2 5 7 5 11 13 3 with
  | .error _ => false
  | .ok out => out.map (fun v => v.val) == #[15, 10, 4]

/-- The right-hand loop sees every column of the chunk, including one that was
    never registered as a query, so it reaches the `get_any_query_index` panic,
    while the left-hand loop, which zips first, does not. -/
def expressionsLazy_kats_ok : Bool :=
  let cs := { permKatCs with
    permutation := { columns := #[{ index := 0, columnType := Any.fixed },
                                  { index := 5, columnType := Any.fixed }] } }
  let sets : Array (SetEvaluated (Fr 17)) :=
    #[{ permutationProductEval := 2, permutationProductNextEval := 3,
        permutationProductLastEval := none }]
  let common : CommonEvaluated (Fr 17) := { permutationEvals := #[7] }
  match expressions (p := 17) cs 5 sets common #[] #[9] #[] 2 5 7 5 11 13 3 with
  | .error (Fault.panic "proofs/src/plonk/circuit.rs:2084") => true
  | _ => false

end Kats

#guard readProductCommitments_kats_ok
#guard committedEvaluate_kats_ok
#guard queries_kats_ok
#guard asI32_kats_ok
#guard commonQueries_kats_ok
#guard expressions_kats_ok
#guard expressionsLazy_kats_ok
end Permutation

end Midfall.Halo2
