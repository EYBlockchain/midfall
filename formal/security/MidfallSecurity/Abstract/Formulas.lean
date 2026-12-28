import MidfallSecurity.Abstract.Chain

/-!
# Own formulas for rows M2 to M6 of `Abs.Accepts` (layer A)

* What this file is: the values the verifier computes in rows M2 (Lagrange and instance values)
  and M3 to M6 (gate, permutation, LogUp and trash identities), written as formulas of the
  parsed proof's evaluations (`Abs.Proof.evals`), the challenges (Core's `Challenges`), the
  public inputs and the key. Since wave 2 (decision S18(b), 2026-12-27) they are the fields
  `lagrange`, `identities` and `denominators` of `Abs.AcceptsZS` and `Abs.Accepts`
  (`Abstract/Accepts.lean`), in place of the two former stand-ins that called the Reference's
  `lagrangeTriple` and `partiallyEvaluateIdentities` (against SECURITY-SPEC §8 rule V4).
* What it is for: the right-hand side of T1. Chapter A §8 records the test against the
  Reference on the toy runs of `Witness/` (all equal); `Abstract/FormulasCheck.lean` keeps a
  small part of it as `#guard` checks on the Reference's own fixtures.
* Where it sits: imports `Abstract/Chain` (for Core's `Challenges`); imported by
  `Abstract/Accepts`. It calls no verifier function on proof data. It reuses key-only Reference
  helpers that compute the shape of the key: `blindingFactors`, `chunkByDegree`,
  `hasSimpleSelectorCol`, `getAnyQueryIndex`, and the counts of `Spec/Schedule`
  (`committedInstanceEvals`, `fixedEvals`, `permSets`, `helperCounts`).
* Main declarations: `omegaPow`, `lag`, `lagrangeOf` (M2), `instanceEvalsOf` (M2), `splitEvals`,
  `fixedEvalsOf`, `evalE`, `gateValues` (M3), `permValues` (M4), `lookupValues`,
  `lookupDenominators`, `denominatorsOf` (M5), `trashValues` (M6), `identitiesOf` (M3 to M6 in
  the verifier's order).
* How to read it: every function returns `Option`; `none` is where the verifier panics on key
  data (a virtual selector, a missing query index, `csDegree < 3`, an unchunkable lookup). The
  LogUp helper identity is written without inverses (`Σ_j Π_{k≠j} f_k`); it agrees with the
  verifier's `product · f_j⁻¹` exactly when no `f_j = f_j(x) + β` is zero, and
  `denominatorsOf` lists the `f_j`, so that the non-zero condition is a field of `Abs.Accepts`
  (the verifier panics on a zero, `logup.rs:460`) and not of the zero-safe `Abs.AcceptsZS`.
* What it does not do: prove anything. The equalities with `lagrangeTriple` and
  `partiallyEvaluateIdentities` are tested (chapter A §8), not proved; the proofs are the work
  of the T1 rows M2 to M6. The values are those of the verifier's reading, for any domain
  record: the Lagrange values use the key's `omega`, `omegaInv` and `barycentricWeight`, not a
  mathematical `ω` (equal under `DomainOk`).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract.Formulas

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

/-! ### M2: Lagrange values and instance values -/

/-- `ω^r` as the key's domain record gives it: `omega ^ r` for `r ≥ 0`, `omegaInv ^ |r|` for
    `r < 0` (the verifier's `rotateOmega 1 r`). -/
def omegaPow (d : EvaluationDomain (Fr p)) (r : Int) : Fr p :=
  if 0 ≤ r then d.omega ^ r.toNat else d.omegaInv ^ r.natAbs

/-- **The Lagrange value at rotation `r`**, as the verifier reads it:
    `L_r(x) = ω^r · (x^n − 1) · w / (x − ω^r)` with `w` the key's barycentric weight (`1/n` under
    `DomainOk`), and `0` when `x = ω^r` (Lean's `0⁻¹ = 0`, as the verifier's batch inversion,
    D13). -/
def lag (d : EvaluationDomain (Fr p)) (x : Fr p) (r : Int) : Fr p :=
  omegaPow d r * ((x ^ d.n - 1) * d.barycentricWeight) * (x - omegaPow d r)⁻¹

/-- **M2, the Lagrange triple**: `l_last = L_{−(bf+1)}(x)`, `l_blind = Σ_{j=1}^{bf} L_{−j}(x)`,
    `l_0 = L_0(x)`, with `bf` the blinding factors. -/
def lagrangeOf (d : EvaluationDomain (Fr p)) (bf : ℕ) (x : Fr p) : LagrangeTriple (Fr p) :=
  { lLast := lag d x (-((bf + 1 : ℕ) : Int)),
    lBlind := ((List.range bf).map fun j => lag d x (-((j + 1 : ℕ) : Int))).sum,
    l0 := lag d x 0 }

/-- **M2, the instance values**, one per instance query in the key's order: a query of the
    committed column (index `< 1`) takes the next evaluation read from the proof; a query of the
    public-input column (index 1) at rotation `ρ` is `I(ω^ρ x) = Σ_j inst[j] · L_{j−ρ}(x)`; any
    other column is `none` (the verifier panics, `verifier.rs:366`). -/
def instanceEvalsOf (cs : ConstraintSystem (Fr p)) (d : EvaluationDomain (Fr p))
    (inst : Array (Fr p)) (x : Fr p) (committed : List (Fr p)) : Option (List (Fr p)) :=
  (go cs.instanceQueries.toList committed)
where
  /-- The walk over the instance queries, with the committed evaluations still unread. -/
  go : List (Column × Rotation) → List (Fr p) → Option (List (Fr p))
    | [], _ => some []
    | q :: qs, cr =>
        if q.1.index < 1 then
          match cr with
          | v :: cr' => (go qs cr').map (v :: ·)
          | [] => (go qs []).map ((0 : Fr p) :: ·)
        else if q.1.index = 1 then
          (go qs cr).map (((List.range inst.size).map fun j =>
            inst.getD j 0 * lag d x ((j : Int) - q.2.int)).sum :: ·)
        else none

/-! ### The evaluations of the proof, by part -/

/-- The evaluations of a proof, cut by the counts of the key in reading order (`evalReads`):
    committed instance values, advice, fixed (non-selector columns), sigma polynomials,
    permutation products (`3k − 1` for `k` sets), per lookup `(m, helpers, Z(x), Z(ωx))`, trash. -/
structure EvalParts (F : Type) where
  /-- One per query of the committed instance column. -/
  committed : List F
  /-- One per advice query. -/
  advice : List F
  /-- One per fixed column that holds no simple selector. -/
  fixedRead : List F
  /-- One per sigma polynomial. -/
  sigma : List F
  /-- The permutation products: per set `z(x)`, `z(ωx)`, and `z(ω^{−(bf+1)} x)` except for the
      last set. -/
  perm : List F
  /-- Per lookup: the multiplicity, the helpers, the accumulator at `x` and at `ωx`. -/
  lookups : List (F × List F × F × F)
  /-- One per trash argument. -/
  trash : List F

/-- Cut a list into blocks of the given sizes. -/
def cut {α : Type} : List Nat → List α → List (List α)
  | [], _ => []
  | k :: ks, l => l.take k :: cut ks (l.drop k)

/-- **The evaluations by part**, by the counts of `evalReads`. -/
def splitEvals (vk : VerifyingKey (Fr p) G₁) (F : Features) (evals : List (Fr p)) :
    EvalParts (Fr p) :=
  let nI := committedInstanceEvals vk F
  let nA := vk.cs.adviceQueries.size
  let nF := fixedEvals vk
  let nS := vk.permutation.commitments.size
  let nP := permEvals (permSets vk)
  let hc := helperCounts vk
  let e1 := evals.drop (nI + nA + nF + nS + nP)
  let lk := cut (hc.map (· + 3)) e1
  { committed := evals.take nI,
    advice := (evals.drop nI).take nA,
    fixedRead := (evals.drop (nI + nA)).take nF,
    sigma := (evals.drop (nI + nA + nF)).take nS,
    perm := (evals.drop (nI + nA + nF + nS)).take nP,
    lookups := (hc.zip lk).map fun (n, b) =>
      (b.getD 0 0, (b.drop 1).take n, b.getD (n + 1) 0, b.getD (n + 2) 0),
    trash := (e1.drop (hc.map (· + 3)).sum).take vk.cs.trashcans.size }

/-- **The fixed values by query**: a query of a simple-selector column has value 1 (it is never
    opened, D10, D11); every other query takes the next fixed evaluation read. Equal to the
    verifier's insert back-fill (`readFixedEvals`) under `CountsAgree`. -/
def fixedEvalsOf (cs : ConstraintSystem (Fr p)) (read : List (Fr p)) : List (Fr p) :=
  go cs.fixedQueries.toList read
where
  /-- The walk over the fixed queries, with the evaluations still unread. -/
  go : List (Column × Rotation) → List (Fr p) → List (Fr p)
    | [], _ => []
    | q :: qs, r =>
        if cs.hasSimpleSelectorCol q.1.index then 1 :: go qs r
        else r.headD 0 :: go qs r.tail

/-! ### M3: the gates -/

/-- **An expression's value** on the named evaluations: each query reads the value of its index,
    a challenge its value; a virtual selector, a query without index or an index out of range has
    no value (the verifier panics there, `mod.rs:532-536`). -/
def evalE (ae fe ie ch : Array (Fr p)) : Expression (Fr p) → Option (Fr p)
  | .constant c => some c
  | .selector _ => none
  | .fixed q => q.index.bind (fe[·]?)
  | .advice q => q.index.bind (ae[·]?)
  | .instance q => q.index.bind (ie[·]?)
  | .challenge c => ch[c.index]?
  | .negated a => (evalE ae fe ie ch a).map (- ·)
  | .sum a b => do
      let u ← evalE ae fe ie ch a
      let v ← evalE ae fe ie ch b
      pure (u + v)
  | .product a b => do
      let u ← evalE ae fe ie ch a
      let v ← evalE ae fe ie ch b
      pure (u * v)
  | .scaled a c => (evalE ae fe ie ch a).map (· * c)

/-- The tag of a gate: the fixed column of its first simple selector, if any (D11). -/
def gateTag (g : Gate (Fr p)) : Option Nat :=
  ((g.queriedSelectors.toList.filter (·.isSimple)).head?).map (·.index)

/-- **M3, the gate values**: for each gate, each polynomial `P`, the pair (tag of the gate,
    `P` on the evaluations), gates in order, polynomials in order. -/
def gateValues (cs : ConstraintSystem (Fr p)) (ae fe ie ch : Array (Fr p)) :
    Option (List (Option Nat × Fr p)) :=
  (cs.gates.toList.mapM fun (g : Gate (Fr p)) =>
    (g.polys.toList.mapM (evalE ae fe ie ch)).map fun es => es.map (gateTag g, ·)).map
    List.flatten

/-! ### M4: the permutation -/

/-- The value of a permutation column at `x`: the evaluation of its query at the current row. -/
def columnValue (cs : ConstraintSystem (Fr p)) (ae fe ie : Array (Fr p)) (col : Column) :
    Option (Fr p) :=
  match cs.getAnyQueryIndex col .cur with
  | .ok i =>
      match col.columnType with
      | .advice _ => ae[i]?
      | .fixed => fe[i]?
      | .instance => ie[i]?
  | .error _ => none

/-- **M4, the permutation values**, in the verifier's order. With `k` product polynomials
    `z_i` (set `i` starts at position `3i` of `pe`), `L = csDegree − 2` columns per chunk,
    `v` the column values and `σ` the sigma values:
    `l_0·(1 − z_0(x))`; `(z_{k−1}(x)² − z_{k−1}(x))·l_last`; for `i = 1..k−1`,
    `(z_i(x) − z_{i−1}(ω^{−(bf+1)}x))·l_0`; for each chunk `c`,
    `(z_c(ωx)·Π_i (v_{c,i} + β·σ_{c,i} + γ) − z_c(x)·Π_i (v_{c,i} + β·x·δ^{cL+i} + γ))
      ·(1 − (l_last + l_blind))`. -/
def permValues (cs : ConstraintSystem (Fr p)) (csDegree k : ℕ) (pe sig : List (Fr p))
    (ae fe ie : Array (Fr p)) (tri : LagrangeTriple (Fr p)) (β γ x δ : Fr p) :
    Option (List (Fr p)) := do
  let L := csDegree - 2
  if L = 0 then none
  let z (i : ℕ) : Fr p := pe.getD (3 * i) 0
  let zω (i : ℕ) : Fr p := pe.getD (3 * i + 1) 0
  let zl (i : ℕ) : Fr p := pe.getD (3 * i + 2) 0
  let cols := cs.permutation.columns.toList
  let first := if k = 0 then [] else [tri.l0 * (1 - z 0)]
  let last := if k = 0 then [] else [(z (k - 1) ^ 2 - z (k - 1)) * tri.lLast]
  let middle := (List.range (k - 1)).map fun i => (z (i + 1) - zl i) * tri.l0
  let nc := min k (min (numChunks cols.length L) (numChunks sig.length L))
  let products ← (List.range nc).mapM fun c => do
    let cc := (cols.drop (c * L)).take L
    let sc := (sig.drop (c * L)).take L
    let vs ← cc.mapM (columnValue cs ae fe ie)
    let left := zω c * ((vs.zip sc).map fun (v, s) => v + β * s + γ).prod
    let right := z c * ((List.range vs.length).map fun i =>
      vs.getD i 0 + β * x * δ ^ (c * L + i) + γ).prod
    pure ((left - right) * (1 - (tri.lLast + tri.lBlind)))
  pure (first ++ last ++ middle ++ products)
where
  /-- `⌈len / L⌉`. -/
  numChunks (len L : ℕ) : ℕ := (len + L - 1) / L

/-! ### M5: LogUp -/

/-- `Σ_i θ^{m−1−i} · e_i`: the compression of `m` expressions, the first with the highest
    power (the verifier's Horner fold `acc·θ + v`). -/
def compress (ae fe ie ch : Array (Fr p)) (θ : Fr p) (es : List (Expression (Fr p))) :
    Option (Fr p) :=
  (es.mapM (evalE ae fe ie ch)).map fun vs =>
    ((List.range vs.length).map fun i => θ ^ (vs.length - 1 - i) * vs.getD i 0).sum

/-- The denominators `f_j = f_j(x) + β` of one lookup's chunks, chunk by chunk (zipped with the
    helper evaluations, as the verifier does). -/
def lookupDenominators (ae fe ie ch : Array (Fr p)) (θ β : Fr p) (arg : LogupChunkedArgument (Fr p))
    (hs : List (Fr p)) : Option (List (List (Fr p))) :=
  ((arg.inputExpressionChunks.toList.zip hs).map (·.1)).mapM fun chunk =>
    chunk.toList.mapM fun input => (compress ae fe ie ch θ input.toList).map (· + β)

/-- **M5, the values of one lookup**: `(l_0 + l_last)·Z(x)`; per chunk `c` with helper `h_c`,
    `h_c·Π_j f_j − Σ_j Π_{k≠j} f_k`; then
    `((Z(ωx) − Z(x) − s·Σ_c h_c)·(t + β) + m)·(1 − (l_last + l_blind))`, with `t` the compressed
    table and `s` the selector. Agrees with the verifier when no `f_j` is zero. -/
def lookupValues (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p)) (θ β : Fr p)
    (arg : LogupChunkedArgument (Fr p)) (ev : Fr p × List (Fr p) × Fr p × Fr p) :
    Option (List (Fr p)) := do
  let (m, hs, zx, zωx) := ev
  let t ← compress ae fe ie ch θ arg.tableExpressions.toList
  let s ← evalE ae fe ie ch arg.selector
  let fss ← lookupDenominators ae fe ie ch θ β arg hs
  let hz := (hs.zip fss).map (·.1)
  let helpers := (hs.zip fss).map fun (h, fs) =>
    h * fs.prod - ((List.range fs.length).map fun j => (fs.eraseIdx j).prod).sum
  pure ([(tri.l0 + tri.lLast) * zx] ++ helpers ++
    [((zωx - zx - s * hz.sum) * (t + β) + m) * (1 - (tri.lLast + tri.lBlind))])

/-- **M5, every LogUp denominator of a run**: the factors `f_j = f_j(x) + β` of every chunk of
    every lookup, lookups in order, chunks in order, as `lookupValues` uses them. The named
    evaluations are those of `identitiesOf` (same `splitEvals`, `instanceEvalsOf`,
    `fixedEvalsOf`). `none` exactly where `identitiesOf` is `none` on the way to the lookups
    (a key-data panic). The Rust verifier panics when one of them is zero (`logup.rs:460`); the
    zero-safe verifier does not. -/
def denominatorsOf (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (ch : Challenges (Fr p)) (evals : List (Fr p)) : Option (List (Fr p)) := do
  let e := splitEvals vk F evals
  let ie := (← instanceEvalsOf vk.cs vk.domain inst ch.x e.committed).toArray
  let ae := e.advice.toArray
  let fe := (fixedEvalsOf vk.cs e.fixedRead).toArray
  let chunked ← vk.cs.lookups.toList.mapM fun l => (l.chunkByDegree vk.csDegree).toOption
  let ds ← (e.lookups.zip chunked).mapM fun (ev, arg) =>
    lookupDenominators ae fe ie ch.user ch.θ ch.β arg ev.2.1
  pure (ds.flatten.flatten)

/-! ### M6: trash -/

/-- **M6, the value of one trash argument**: `Σ_i c^{m−1−i}·e_i − (1 − q)·T(x)`, with `c` the
    trash challenge, `e_i` the constraint expressions, `q` the selector, `T(x)` its evaluation. -/
def trashValues (ae fe ie ch : Array (Fr p)) (c : Fr p) (arg : TrashArgument (Fr p))
    (te : Fr p) : Option (Fr p) := do
  let comp ← compress ae fe ie ch c arg.constraintExpressions.toList
  let q ← evalE ae fe ie ch arg.selector
  pure (comp - (1 - q) * te)

/-! ### M3 to M6 together -/

/-- **The identity values of a run (M3 to M6)**, tagged as `Abs.Values.ids` is: the gates with
    their tags, then the permutation, LogUp and trash values, untagged. A function of the key,
    the environment's `δ`, the public inputs, the challenges and the evaluations of the parsed
    proof. -/
def identitiesOf (δ : Fr p) (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (ch : Challenges (Fr p)) (evals : List (Fr p)) : Option (List (Option Nat × Fr p)) := do
  let bf ← vk.cs.blindingFactors.toOption
  let tri := lagrangeOf vk.domain bf ch.x
  let e := splitEvals vk F evals
  let ie := (← instanceEvalsOf vk.cs vk.domain inst ch.x e.committed).toArray
  let ae := e.advice.toArray
  let fe := (fixedEvalsOf vk.cs e.fixedRead).toArray
  let gates ← gateValues vk.cs ae fe ie ch.user
  let perm ← permValues vk.cs vk.csDegree (permSets vk) e.perm e.sigma ae fe ie tri ch.β ch.γ
    ch.x δ
  let chunked ← vk.cs.lookups.toList.mapM fun l => (l.chunkByDegree vk.csDegree).toOption
  let lk ← (e.lookups.zip chunked).mapM fun (ev, arg) =>
    lookupValues ae fe ie ch.user tri ch.θ ch.β arg ev
  let tr ← (e.trash.zip vk.cs.trashcans.toList).mapM fun (te, arg) =>
    trashValues ae fe ie ch.user ch.trash arg te
  pure (gates ++ (perm ++ lk.flatten ++ tr).map (none, ·))

end Midfall.Security.Abstract.Formulas
