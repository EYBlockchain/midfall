import Midfall.Proofs.Algebra.Stages.QuotientPlan

/-!
# Midfall.Proofs.Algebra.Stages.QuotientFamilies: inside the permutation and lookup bodies

## Purpose
The bodies for the permutation and the lookups are the longest pieces of the quotient block: they
build tables in the interpreter's stack region and loop over them. The theorems about them are cut
into parts (`Stages/Quotient/Perm*.lean`, `Lookup*.lean`), and this file has what the cuts need: the
values as closed forms, the variables and the tables between two parts. Layer: algebra (SPEC §10).

## Main definitions
* `PermArg`, `permVals`: the permutation's identities as a closed form over the columns' values;
  `permArgOf`: from the values of the identities.
* `permHead`, `PermV`: the variables of the permutation body. `PermTabs`: its five
  tables. `PermSizes`: the plan's sizes are the argument's. `permColsPC`: its inner loop.
* `lkHead`, `lkNames`: the variables of the lookup body. `LkRel`: a planned lookup, the lookup of
  the key and the evaluations. `FactorTab`: the table of factors.
* `trashVal`: the value of a trash argument.
* `stackPW`, `numerW`: slots.

## Main statements
* `permHead_sem`, `lkHead_sem`: the first lines of the two bodies declare `permHead`, `lkHead`.
* `permKats_ok`, `trashKats_ok` (checks): `permVals` and `trashVal` are the Reference's values on a
  small field.

## Proof strategy
The first lines are run by computation; the inputs are in the store by `QuotIn`.

## Assumptions
None.

## Not covered
The statements about the code: `permBody_adds` and `lookups_adds` (`Stages/Quotient/Block.lean`).

## References
Rust: `plonk/permutation.rs:186-282`, `trash.rs:58-89`; generator:
`src/lowering/quotient.rs:1358-1534` (permutation), `1542-1755` (lookups).
`Midfall/Ir/Blocks/Quotient/{Permutation,Lookup}.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan ThetaSlot)
open Midfall.Gen.Quotient

/-! ### The permutation's identities as a closed form -/

/-- **What the permutation's identities are computed from.** -/
structure PermArg (F : Type) where
  /-- The value of each column of the argument at `x`. -/
  vals : List F
  /-- The evaluation of each permutation polynomial. -/
  sigmas : List F
  /-- For each product: at `x`, at `ωx`, and at `ω^last x` for all but the last. -/
  zs : List (F × F × Option F)
  /-- The number of columns of a set. -/
  chunk : Nat
  /-- The generator of the cosets. -/
  delta : F
  /-- `l_0(x)`. -/
  l0 : F
  /-- `l_last(x)`. -/
  lLast : F
  /-- The sum of the Lagrange values of the blinding rows. -/
  lBlind : F
  /-- `β`. -/
  beta : F
  /-- `γ`. -/
  gamma : F
  /-- `x`. -/
  x : F

section Perm
variable {F : Type} [CommRing F] (A : PermArg F)

/-- The columns of set `s`, each with its number, its value and its permutation evaluation. -/
def PermArg.cols (s : Nat) : List ((F × F) × Nat) :=
  (((A.vals.zip A.sigmas).zipIdx).drop (s * A.chunk)).take A.chunk

/-- **The identity of set `s`**, whose product is `z`: the step of the product from row to row,
    where the row is usable (`permutation.rs:235-281`). The coset of column `j` has the factor
    `δ^j`. -/
def PermArg.setVal (z : F × F × Option F) (s : Nat) : F :=
  (1 - (A.lLast + A.lBlind)) *
    (z.2.1 * ((A.cols s).map fun c => c.1.1 + A.beta * c.1.2 + A.gamma).prod -
      z.1 * ((A.cols s).map fun c => c.1.1 + A.beta * A.x * A.delta ^ c.2 + A.gamma).prod)

/-- The first two identities: the first product starts at 1, the last one ends at 0 or 1. -/
def permBoundary : List F :=
  match A.zs with
  | [] => []
  | z :: zs =>
      let e := ((z :: zs).getLastD z).1
      [A.l0 * (1 - z.1), A.lLast * (e * e - e)]

/-- The links: each product but the first starts where the one before it ends. -/
def permLinks : List F :=
  ((A.zs.drop 1).zip A.zs).map fun s => A.l0 * (s.1.1 - s.2.2.2.getD 0)

/-- **All identities of the permutation argument**, in the order of the Reference. None without a
    product. -/
def permVals : List F := permBoundary A ++ permLinks A ++ A.zs.zipIdx.map fun z => A.setVal z.1 z.2

end Perm

/-- **The permutation argument of a circuit**, from the values `a` of the identities: a column's
    value is the evaluation of its query at the current row, as the Reference looks it up
    (`permutation.rs:246-252`); 0 where that fails (`permQueried` excludes it). -/
def permArgOf {q : ℕ} [Fact (Nat.Prime q)] (a : IdIn (Fr q)) (cs : ConstraintSystem (Fr q))
    (deg : Nat) (delta : Fr q) : PermArg (Fr q) where
  vals := cs.permutation.columns.toList.map fun c =>
    okD 0 (Permutation.columnEval cs c a.advice a.fixed a.inst)
  sigmas := a.sigma.toList
  zs := a.sets.toList.map fun s =>
    (s.permutationProductEval, s.permutationProductNextEval, s.permutationProductLastEval)
  chunk := deg - 2
  delta := delta
  l0 := a.l0
  lLast := a.lLast
  lBlind := a.lBlind
  beta := a.beta
  gamma := a.gamma
  x := a.x

/-- **The value of a trash argument** with the evaluation `ev` (`trash.rs:58-89`): the constraints
    compressed by the trash challenge, minus `ev` where the selector is not 1. -/
def trashVal {q : ℕ} [Fact (Nat.Prime q)] (a : IdIn (Fr q)) (ev : Fr q)
    (t : TrashArgument (Fr q)) : Fr q :=
  compT a a.tau t.constraintExpressions - (1 - exprT a t.selector) * ev

/-! ### Slots -/

/-- The first `n` words of the stack region. -/
def stackPW (n : Nat) (k : Slot) : Prop := ∃ i < n, k = .mem "stack" i

/-- The main accumulator. -/
def numerW (k : Slot) : Prop := k = .mem "numer" 0

/-! ### Inside the permutation body -/

section PermBody
variable (P : NativePlan) (pp : PermPlan)

/-- **The variables that the permutation body declares first** (`permHeadPC`), the last one in
    front: `δ`, the addresses of the tables, the sizes, `δ` to the size of a set. -/
def permHead : Vars :=
  ([("delta", pp.delta), ("q_perm_vals", P.stack), ("q_perm_sigmas", P.stack + 32 * pp.n),
    ("q_perm_z_cur", P.stack + 32 * pp.kCur), ("q_perm_z_next", P.stack + 32 * pp.kNext),
    ("q_perm_z_last", P.stack + 32 * pp.kLast),
    ("q_perm_delta_base_ptr", P.stack + 32 * pp.kDelta), ("q_perm_num_cols", pp.n),
    ("q_perm_num_sets", pp.m), ("q_perm_chunk_len", pp.chunk),
    ("q_perm_delta_chunk", pp.deltaChunk)].map fun e => (e.1, BitVec.ofNat 256 e.2)).reverse

/-- **The first lines of the permutation body** declare these variables. -/
theorem permHead_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (P : NativePlan) (pp : PermPlan)
    (V0 : Vars) (σ : Store) :
    semL C env ω (toACodeL (permHeadPC P pp)) V0 σ = .next (permHead P pp ++ V0) σ := by
  simp [permHeadPC, permHead, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval,
    pm, pd]

/-- **The variables after the boundary**: two more, `q_perm_eval`, which every identity assigns, and
    `q_perm_zn`, which is not read again. -/
def PermV (V0 V : Vars) : Prop :=
  ∃ v z, V = ("q_perm_zn", z) :: ("q_perm_eval", v) :: (permHead P pp ++ V0)

/-- **The five tables**, at the start of the stack region: the columns' values, their permutation
    evaluations, the products at `x`, at `ωx`, and at `ω^last x` for all products but the last. -/
structure PermTabs (A : PermArg (Fr r)) (σ : Store) : Prop where
  /-- The columns. -/
  vals : ∀ j < pp.n, σ (.mem "stack" j) = wd (A.vals.getD j 0)
  /-- The permutation evaluations. -/
  sigmas : ∀ j < pp.n, σ (.mem "stack" (pp.n + j)) = wd (A.sigmas.getD j 0)
  /-- The products at `x`. -/
  cur : ∀ s < pp.m, σ (.mem "stack" (pp.kCur + s)) = wd (A.zs.getD s (0, 0, none)).1
  /-- The products at `ωx`. -/
  next : ∀ s < pp.m, σ (.mem "stack" (pp.kNext + s)) = wd (A.zs.getD s (0, 0, none)).2.1
  /-- The products at `ω^last x`. -/
  last : ∀ s < pp.m - 1, σ (.mem "stack" (pp.kLast + s)) =
    wd ((A.zs.getD s (0, 0, none)).2.2.getD 0)

/-- **The sizes of the plan are those of the argument.** `last`: every product but the last
    has its value at `ω^last x`. -/
structure PermSizes (A : PermArg (Fr r)) : Prop where
  /-- The columns. -/
  n : A.vals.length = pp.n
  /-- The permutation evaluations. -/
  sigmas : A.sigmas.length = pp.n
  /-- The sets. -/
  m : A.zs.length = pp.m
  /-- The size of a set. -/
  chunk : A.chunk = pp.chunk
  /-- It is not 0. -/
  pos : 0 < pp.chunk
  /-- There are as many sets as the columns need. -/
  sets : pp.m = (pp.n + pp.chunk - 1) / pp.chunk
  /-- The generator of the cosets. -/
  delta : pp.delta = A.delta.val
  /-- The values at `ω^last x`. -/
  last : ∀ s < pp.m, (A.zs.getD s (0, 0, none)).2.2.isSome = decide (s + 1 < pp.m)

/-- The loop over the columns of set `s`: part of `permSetsPC`. -/
def permColsPC (s : Nat) : PCode :=
  .forN (min (s * pp.chunk + pp.chunk) pp.n - s * pp.chunk)
    [.letE "q_perm_j" (pv "q_perm_start")]
    (.op2 .lt (pv "q_perm_j") (pv "q_perm_end"))
    (fun _ => [.assign "q_perm_j" (padd (pv "q_perm_j") (pd 1))])
    (fun t => permColPC P pp (s * pp.chunk + t)) .line

end PermBody

/-! ### Inside the lookup body -/

/-- **The variables that the lookup body declares first** (`lookupHeadPC`), the last one in front:
    the addresses of the three tables of `M` words, the Lagrange values, their sum `l_0 + l_last`,
    the factor `1 - (l_last + l_blind)`, `β`, `θ`. -/
def lkHead (P : NativePlan) (M : Nat) (a : IdIn (Fr r)) : Vars :=
  [("q_lookup_f", BitVec.ofNat 256 P.stack),
   ("q_lookup_prefix", BitVec.ofNat 256 (P.stack + 32 * M)),
   ("q_lookup_suffix", BitVec.ofNat 256 (P.stack + 32 * (2 * M))),
   ("q_lookup_l0", wd a.l0), ("q_lookup_llast", wd a.lLast), ("q_lookup_lblind", wd a.lBlind),
   ("q_lookup_lsum", wd (a.l0 + a.lLast)), ("q_lookup_active", wd (1 - (a.lLast + a.lBlind))),
   ("q_lookup_beta", wd a.beta), ("q_lookup_theta", wd a.theta)].reverse

/-- **The first lines of the lookup body** declare these variables, from the inputs. -/
theorem lkHead_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) {p : Plan} {G : Type}
    {rd : Reads (Fr r) G} {lg : Lagr (Fr r)} {vk : VerifyingKey (Fr r) G} (M : Nat) {V0 : Vars}
    (hr : look V0 "r" = some rW) {σ : Store} (h : QuotIn p (rd, lg) σ) :
    semL C env ω (toACodeL (lookupHeadPC p.quotientMap.toNativePlan M)) V0 σ =
      .next (lkHead p.quotientMap.toNativePlan M (idInOf p.protocol vk rd lg) ++ V0) σ := by
  have h1 : (1#256 : U256) = wd 1 := by rw [wd, ZMod.val_one]
  have e : ∀ s : ThetaSlot, dataIx p.quotientMap.dataBase (p.layout.slot s) = slotIx p s :=
    fun _ => rfl
  simp [lookupHeadPC, lkHead, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval,
    pm, pd, NativePlan.named, pv, look_cons, hr]
  simp only [show p.quotientMap.theta = p.layout.slot .theta from rfl,
    show p.quotientMap.beta = p.layout.slot .beta from rfl,
    show p.quotientMap.l0 = p.layout.slot .l0 from rfl,
    show p.quotientMap.lLast = p.layout.slot .lLast from rfl,
    show p.quotientMap.lBlind = p.layout.slot .lBlind from rfl, e, h.theta, h.beta, h.l0, h.lLast,
    h.lBlind, h1, wd_add, wd_sub]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The names of `lkHead`, and `r` and `y`: what the lines of a lookup read from outside. -/
def lkNames : List String :=
  ["q_lookup_f", "q_lookup_prefix", "q_lookup_suffix", "q_lookup_l0", "q_lookup_llast",
    "q_lookup_lblind", "q_lookup_lsum", "q_lookup_active", "q_lookup_beta", "q_lookup_theta",
    "r", "y"]

/-- **The word `w` of an evaluation is in the store**: the word of the region `data` at its
    address. -/
def wordOf (p : Plan) (σ : Store) (w : EvalWord) : U256 :=
  σ (.mem "data" (datIx p w.addr))

/-- **A lookup's plan is that of the lookup `la` of the key**, and its words hold the evaluations
    `ev`.

    `nonempty`: the Reference's value of a chunk without inputs is the helper's evaluation `h`, the
    contract's is 0 (`lkChunkPC`). `chunk_by_degree` never makes such a chunk. -/
structure LkRel (p : Plan) (cs : ConstraintSystem (Fr r)) (l : LookupPlan)
    (la : LogupChunkedArgument (Fr r)) (ev : Logup.Evals (Fr r)) (σ : Store) : Prop where
  /-- The multiplicities. -/
  m : wordOf p σ l.m = wd ev.multiplicitiesEval
  /-- The helpers, one for each chunk. -/
  hs : l.hs.map (wordOf p σ) = ev.helperEvals.toList.map wd
  /-- The running sum at `x`. -/
  z : wordOf p σ l.z = wd ev.accumulatorEval
  /-- The running sum at `ωx`. -/
  zNext : wordOf p σ l.zNext = wd ev.accumulatorNextEval
  /-- The inputs. -/
  chunks : la.inputExpressionChunks.toList.mapM (fun ins =>
    ins.toList.mapM (lowerAll cs p.qWords)) = .ok l.chunks
  /-- One helper for each chunk. -/
  size : l.hs.length = l.chunks.length
  /-- No chunk is empty. -/
  nonempty : ∀ c ∈ l.chunks, c ≠ []
  /-- The table. -/
  table : lowerAll cs p.qWords la.tableExpressions = .ok l.table
  /-- The selector. -/
  selector : liftQ (lowerN cs p.qWords.toQLayout la.selector) = .ok l.selector

/-- **The table of factors**: the denominators `fs` of a chunk from the first word of the stack
    region on. -/
def FactorTab (fs : List (Fr r)) (σ : Store) : Prop :=
  ∀ i < fs.length, σ (.mem "stack" i) = wd (fs.getD i 0)

/-! ### Known values -/

section Kats

/-- The small field of the known values. -/
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- **The closed form is the Reference's**, and in the same order, for 0 to 5 columns in sets of 1,
    2 and 3 columns, with different values, one of them 0. -/
def permKats_ok : Bool :=
  (List.range 6).all fun n => [1, 2, 3].all fun chunk =>
    let col (i : Nat) : Column := { index := i, columnType := Any.fixed }
    let cs : ConstraintSystem (Fr 17) := { ConstraintSystem.default with
      numFixedColumns := n
      fixedQueries := ((List.range n).map fun i => (col i, Rotation.cur)).toArray
      permutation := { columns := ((List.range n).map col).toArray } }
    let m := (n + chunk - 1) / chunk
    let v (k i : Nat) : Fr 17 := ((k * i * i + 3 * i + k : ℕ) : Fr 17)
    let a : IdIn (Fr 17) :=
      { advice := #[], fixed := ((List.range n).map (v 5)).toArray, inst := #[], chal := #[]
        sigma := ((List.range n).map (v 7)).toArray
        sets := ((List.range m).map fun s =>
          ⟨v 2 s, v 11 s, if s + 1 = m then none else some (v 6 s)⟩).toArray
        lookups := #[], trash := #[], theta := 3, beta := 8, gamma := 1, tau := 1, x := 5
        l0 := 4, lLast := 6, lBlind := 9 }
    match Permutation.expressions cs (chunk + 2) a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst a.l0
        a.lLast a.lBlind a.beta a.gamma a.x 3 with
    | .ok r => r.toList == permVals (permArgOf a cs (chunk + 2) 3) && r.size == if n = 0 then 0
        else 2 * m + 1
    | .error _ => false

#guard permKats_ok

/-- The value of a trash argument is the Reference's, with constraints and without. -/
def trashKats_ok : Bool :=
  let a : IdIn (Fr 17) :=
    { advice := #[9, 0, 5], fixed := #[], inst := #[], chal := #[], sigma := #[], sets := #[],
      lookups := #[], trash := #[], theta := 3, beta := 8, gamma := 1, tau := 6, x := 5
      l0 := 4, lLast := 6, lBlind := 9 }
  let e (i : Nat) : Expression (Fr 17) :=
    .advice { index := some i, columnIndex := i, rotation := .cur, phase := ⟨0⟩ }
  [#[], #[e 0], #[e 0, e 1, .constant 5]].all fun es => (List.range 3).all fun i =>
    let t : TrashArgument (Fr 17) := { name := "t", selector := e i, constraintExpressions := es }
    match Trash.expressions ⟨4⟩ t a.tau a.advice a.fixed a.inst a.chal with
    | .ok r => r.toList == [trashVal a 4 t]
    | .error _ => false

#guard trashKats_ok

end Kats

end Midfall.Proofs.Algebra.Stages
