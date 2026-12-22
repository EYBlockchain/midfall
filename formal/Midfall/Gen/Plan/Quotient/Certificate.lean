import Midfall.Gen.Plan.Quotient.Parts
import Midfall.Reference.Common.Keccak
import Midfall.Reference.Exec.Native

/-!
# Midfall.Gen.Plan.Quotient.Certificate: the hash of the quotient's certificate

## Purpose
Rust describes the compiled quotient in a file for readers, the *certificate*: every identity,
where its value goes, how it is computed, and its expression. The hash of this description is a word
of the key's header and a constant of the verifier, which compares the two. Both contracts print it,
so the generator must compute it. Nothing else depends on it: no theorem speaks of its value.
Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `VExpr.tree`: the expression that a printed value stands for.
* `permTrees`, `lookupTrees`, `trashTrees`: **the identities of the three families that are not
  gates**, as expressions.
* `exprBytes`: an expression as bytes. `domainHash`: a hash with a label in front.
* `Entry`, `entries`: one line of the certificate, and all of them.
* `certificateHash`: **the hash**.

## Main statements
None (definitions only).

## Proof strategy
Not applicable. `midfall-corpus --certificate` compares the hash of every expression, and the hash
of the whole, with the recorded certificate of every circuit of the version 1 profile.

## Assumptions
None.

## Not covered
The names of gates and constraints, which Rust writes into the file but leaves out of the hash.

A lookup without inputs in a chunk: Rust's expression is then the constant 0, and so it is here, but
no recorded circuit has one.

## References
`proofs/solidity-verifier/src/lowering` at the pin `33281c58`: `diagnostics.rs:165-440` (the
certificate and its bytes); `quotient_numerator/yul_emit.rs:257-705` (the identities);
`quotient_numerator/vm/mod.rs:1234-1280` (how Rust reads the printed lines back as expressions),
`604-612` (the numbers of the named words).
-/
set_option autoImplicit false

/-- **The expression that a printed value stands for**: what Rust gets when it reads the lines back
    (`quotient_yul_expr`, `quotient.rs:913-919`). Each variable is replaced by its value. A negation
    is printed as `addmod(0, sub(r, a), r)`, hence the 0. The only word with a name is
    `INSTANCE_EVAL_MPTR`. A fifth power does not occur: these lines are printed without the helper
    `q_pow5`. -/
def Midfall.Ir.Qvm.VExpr.tree {p : ℕ} :
    Midfall.Ir.Qvm.VExpr → Midfall.Gen.Quotient.QExpr (Midfall.Fr p)
  | .lit c => .const c
  | .word _ (.at a) => .mem (.lit a)
  | .word _ (.sym _ _) => .mem (.token Midfall.Gen.Quotient.instanceEvalToken)
  | .neg a => .add (.const 0) (.neg a.tree)
  | .add a b => .add a.tree b.tree
  | .mul a b => .mul a.tree b.tree
  | .mul3 a b c => .mul (.mul a.tree b.tree) c.tree
  | .pow5 a => .mul (.mul (.mul (.mul a.tree a.tree) a.tree) a.tree) a.tree

namespace Midfall.Gen.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2

/-! ### The identities as expressions -/

section Trees
variable {p : ℕ}

/-- `L_0_MPTR`: the first Lagrange polynomial at `x`. -/
private def l0T : QExpr (Fr p) := .mem (.token 1)
/-- `L_LAST_MPTR`: that of the last usable row. -/
private def lLastT : QExpr (Fr p) := .mem (.token 2)
/-- `L_BLIND_MPTR`: the sum of those of the blinding rows. -/
private def lBlindT : QExpr (Fr p) := .mem (.token 3)
/-- `BETA_MPTR`. -/
private def betaT : QExpr (Fr p) := .mem (.token 4)
/-- `GAMMA_MPTR`. -/
private def gammaT : QExpr (Fr p) := .mem (.token 5)
/-- `X_MPTR`. -/
private def xT : QExpr (Fr p) := .mem (.token 6)
/-- `THETA_MPTR`. -/
private def thetaT : QExpr (Fr p) := .mem (.token 7)
/-- `TRASH_CHALLENGE_MPTR`. -/
private def trashT : QExpr (Fr p) := .mem (.token 8)

/-- `a - b`. -/
private def subT (a b : QExpr (Fr p)) : QExpr (Fr p) := .add a (.neg b)

/-- The value of a word. -/
private def wordT (w : EvalWord) : QExpr (Fr p) := (VExpr.word "" w).tree

/-- An expression of the constraint system, as the emitter computes it. -/
private def evalT (e : NExpr) : QExpr (Fr p) := (e.eval false).tree

/-- Expressions compressed by the challenge `ch`: `acc · ch + e` for each, from 0
    (`compress_expressions`, `yul_emit.rs:740-763`). -/
private def compressT (ch : QExpr (Fr p)) (es : List NExpr) : QExpr (Fr p) :=
  es.foldl (fun acc e => .add (.mul acc ch) (evalT e)) (.const 0)

/-- The items of a list from number `i` on, `k` of them. -/
private def slice {α : Type} (l : List α) (i k : Nat) : List α := (l.drop i).take k

/-- **The two products of set `i`**, over the columns of the set:
    `active · (z(ωx) · ∏ (v + β·σ + γ) - z(x) · ∏ (v + δⁱ·β·x + γ))` (`yul_emit.rs:358-437`). `set`
    is the set's product at `x` and at `ωx`. -/
private def permSetT (P : PermPlan) (i : Nat) (set : EvalWord × EvalWord) : QExpr (Fr p) :=
  let val (v : Option EvalWord) : QExpr (Fr p) := (v.map wordT).getD (.const 1)
  let vals := slice P.vals (i * P.chunk) P.chunk
  let left := (vals.zip (slice P.sigmas (i * P.chunk) P.chunk)).foldl
    (fun acc c => .mul acc (.add (.add (val c.1) (.mul betaT (wordT c.2))) gammaT)) (wordT set.2)
  let start := .mul (.mul betaT xT) (.const ((P.delta : Fr p) ^ (i * P.chunk)))
  let right := vals.foldl (fun s v =>
      (.mul s.1 (.add (.add (val v) s.2) gammaT), .mul s.2 (.const (P.delta : Fr p))))
    (wordT set.1, start)
  .mul (subT (.const 1) (.add lLastT lBlindT)) (subT left right.1)

/-- **The permutation identities** (`permutation_computations`, `yul_emit.rs:257-440`): the first
    set's product starts at 1; the last one ends at 0 or 1; each set starts where the one before
    ends; and the two products of each set. None without columns. -/
def permTrees (P : PermPlan) : List (QExpr (Fr p)) :=
  match P.zs.head?, P.zs.getLast? with
  | some z0, some zn =>
      [.mul l0T (subT (.const 1) (wordT z0.1)),
       .mul lLastT (subT (.mul (wordT zn.1) (wordT zn.1)) (wordT zn.1))] ++
      ((P.zs.drop 1).zip P.zs).filterMap (fun z =>
        z.2.2.2.map fun last => .mul l0T (subT (wordT z.1.1) (wordT last))) ++
      P.zs.mapIdx fun i z => permSetT P i (z.1, z.2.1)
  | _, _ => []

/-- **The identity of one chunk**, with its helper at `h`: `h · ∏ fⱼ - ∑ⱼ ∏_{k≠j} f_k`, where `fⱼ`
    is input `j`, compressed, plus β (`yul_emit.rs:503-592`). The products without one factor are
    products of a prefix and a suffix, each starting with 1. -/
private def chunkT (ins : List (List NExpr)) (h : EvalWord) : QExpr (Fr p) :=
  let f := ins.map fun es => QExpr.add (compressT thetaT es) betaT
  match f with
  | [] => .const 0
  | f0 :: fs =>
      let step (acc : List (QExpr (Fr p))) (g : QExpr (Fr p)) :=
        .mul (acc.headD (.const 1)) g :: acc
      -- `prefix[j]` in order; `suffix[j]` in order
      let pre := (f.dropLast.foldl step [.const 1]).reverse
      let suf := fs.reverse.foldl step [.const 1]
      let sum := match List.zipWith QExpr.mul pre suf with
        | [] => .const 0
        | t :: ts => ts.foldl .add t
      subT (.mul (wordT h) (fs.foldl .mul f0)) sum

/-- **The identities of one lookup** (`lookup_computations`, `yul_emit.rs:462-659`): the running sum
    is 0 at both ends; one identity for each chunk; and the step of the running sum. -/
def lookupTrees (P : LookupPlan) : List (QExpr (Fr p)) :=
  let sumH := match P.hs with
    | [] => .const 0
    | h :: hs => hs.foldl (fun acc h => .add acc (wordT h)) (wordT h)
  let diff := subT (wordT P.zNext) (.add (wordT P.z) (.mul (evalT P.selector) sumH))
  let table := .add (compressT thetaT P.table) betaT
  .mul (.add l0T lLastT) (wordT P.z) ::
    (P.chunks.zip P.hs).map (fun c => chunkT c.1 c.2) ++
  [.mul (subT (.const 1) (.add lLastT lBlindT)) (.add (.mul diff table) (wordT P.m))]

/-- **The identity of a trash argument** with the constraints `es`, the selector `s` and its
    evaluation at `ev`: the constraints compressed by the trash challenge, minus `(1 - s) · ev`
    (`trashcan_computations`, `yul_emit.rs:646-714`). -/
def trashTree (es : List NExpr) (s : NExpr) (ev : Nat) : QExpr (Fr p) :=
  subT (compressT trashT es) (.mul (subT (.const 1) (evalT s)) (.mem (.lit ev)))

/-- The identities of all trash arguments, in the key's order. -/
def trashTrees (cs : ConstraintSystem (Fr p)) (W : QWords) : Except CError (List (QExpr (Fr p))) :=
  (cs.trashcans.toList.zip W.trash).mapM fun t => do
    .ok (trashTree (← lowerAll cs W t.1.constraintExpressions)
      (← liftQ (lowerN cs W.toQLayout t.1.selector)) t.2)

end Trees

/-! ### Bytes -/

/-- A number in 8 bytes, the highest first (`put_usize`, `diagnostics.rs:429-438`). -/
def u64Bytes (n : Nat) : List UInt8 := (natToBytesBE n 8).data.toList

/-- A number in 32 bytes, the highest first (`put_u256`, `diagnostics.rs:440-442`). -/
def u256Bytes (n : Nat) : List UInt8 := (natToBytesBE n 32).data.toList

/-- Bytes with their number in front (`put_bytes`, `diagnostics.rs:424-427`). -/
def sizedBytes (b : List UInt8) : List UInt8 := u64Bytes b.length ++ b

/-- Numbers with their number in front (`put_usize_vec`, `diagnostics.rs:417-422`). -/
def u64sBytes (l : List Nat) : List UInt8 := u64Bytes l.length ++ l.flatMap u64Bytes

/-- **An expression as bytes** (`encode_expr`, `encode_mem`, `diagnostics.rs:297-340`). -/
def exprBytes {p : ℕ} : QExpr (Fr p) → List UInt8
  | .const c => 1 :: u256Bytes c.val
  | .mem (.lit q) => 2 :: 1 :: u64Bytes q
  | .mem (.token t) => [2, 2, UInt8.ofNat t]
  | .add a b => 3 :: (exprBytes a ++ exprBytes b)
  | .mul a b => 4 :: (exprBytes a ++ exprBytes b)
  | .neg a => 5 :: exprBytes a

/-- **A hash with a label**: of the label, the number of bytes and the bytes (`hash_bytes`,
    `diagnostics.rs:408-415`). -/
def domainHash (H : Hash) (label : String) (b : List UInt8) : Nat :=
  (H ⟨(asciiBytes label).data ++ (sizedBytes b).toArray⟩).toNat

/-! ### The certificate -/

/-- **What the certificate says of an identity**, as bytes where only the bytes matter. -/
structure Entry (p : ℕ) where
  /-- Where it comes from (`encode_source`, `diagnostics.rs:342-377`). -/
  source : List UInt8
  /-- How it is computed (`encode_execution`, `diagnostics.rs:389-401`). -/
  execution : List UInt8
  /-- The accumulator or bucket. -/
  target : Target
  /-- Its expression. -/
  expr : QExpr (Fr p)

section
variable {p : ℕ} (cs : ConstraintSystem (Fr p)) (deg : Nat) (W : QWords)

/-- How each gate is computed: 1 before the interpreter's loop, 2 by bytecode, 5 by generated code
    with its number. `k` is the number of the next native gate. -/
def gateExecutions : Nat → List Form → List (List UInt8)
  | _, [] => []
  | k, .inline :: fs => [1] :: gateExecutions k fs
  | k, .bytecode :: fs => [2] :: gateExecutions k fs
  | k, .native :: fs => (5 :: u64Bytes k) :: gateExecutions (k + 1) fs

/-- Where each gate identity comes from: the gate's number, and twice the number of the polynomial
    in it, because a constraint and its polynomial have the same number. -/
def gateSources : List (List UInt8) :=
  cs.gates.toList.zipIdx.flatMap fun g => (List.range g.1.polys.size).map fun j =>
    1 :: (u64Bytes g.2 ++ u64Bytes j ++ u64Bytes j)

/-- **The entries of all identities**, in the order in which the powers of `y` are counted: gates,
    permutation, lookups, trash. `P` is the compiled program, `forms` how each gate is computed. -/
def entries (P : Program p) (forms : List Form) : Except CError (List (Entry p)) := do
  let gates := (P.gates.zip ((gateSources cs).zip (gateExecutions 0 forms))).map fun g =>
    { source := g.2.1, execution := g.2.2, target := g.1.target, expr := g.1.expr : Entry p }
  let main (source : List UInt8) (execution : UInt8) (expr : QExpr (Fr p)) : Entry p :=
    { source, execution := [execution], target := .main, expr }
  let perm := (permTrees (← permPlan cs deg W)).mapIdx fun i e => main (2 :: u64Bytes i) 3 e
  let ls := (← lookupPlans cs deg W).zipIdx.flatMap fun l => (lookupTrees l.1).map (l.2, ·)
  let look := ls.mapIdx fun i e => main (3 :: (u64Bytes i ++ u64Bytes e.1)) 4 e.2
  let trash := (← trashTrees cs W).mapIdx fun i e => main (4 :: u64Bytes i) 6 e
  .ok (gates ++ perm ++ look ++ trash)

/-- The bytes of entry number `i`, with its gap (`diagnostics.rs:230-248`). -/
def Entry.bytes (e : Entry p) (i : Nat) (gap : Option Nat) : List UInt8 :=
  let target := match e.target with
    | .main => [1]
    | .sel s => 2 :: u64Bytes s
  let gap := match gap with
    | some g => 1 :: u64Bytes g
    | none => [0]
  u64Bytes i ++ e.source ++ target ++ gap ++ e.execution ++ sizedBytes (exprBytes e.expr)

/-- **The certificate as bytes** (`quotient_certificate_hash_for`, `diagnostics.rs:214-250`): the
    version, the number of identities of each family, the buckets and their tails, the hashes of the
    program and of its constants, and the entries. -/
def certificateBytes (H : Hash) (P : Program p) (forms : List Form) :
    Except CError (List UInt8) := do
  let es ← entries cs deg W P forms
  let c ← countsOf cs deg
  .ok (sizedBytes (asciiBytes "midfall.quotient.certificate.v1").data.toList ++
    [1, P.gates.length, c.perm, c.lookup, c.trash].flatMap u64Bytes ++
    u64sBytes (selectorCols cs) ++ u64sBytes P.tails ++
    u256Bytes (domainHash H "midfall.qcert.bytecode.v1" P.bytes) ++
    u256Bytes (domainHash H "midfall.qcert.constants.v1"
      (u64Bytes P.consts.length ++ P.consts.flatMap fun c => u256Bytes c.toNat)) ++
    u64Bytes es.length ++
    ((es.zip P.gaps).zipIdx.flatMap fun e => e.1.1.bytes e.2 e.1.2))

/-- **The hash of the certificate**, the word `certHash` of the key's header. `H` is Keccak-256. -/
def certificateHash (H : Hash) (P : Program p) (forms : List Form) : Except CError Nat := do
  .ok (domainHash H "midfall.qcert.root.v1" (← certificateBytes cs deg W H P forms))

end

end Midfall.Gen.Quotient
