import Midfall.Gen.Plan.Compiler
import Midfall.Spec.Supported
import Midfall.Proofs.Coverage.Sections.QuotientPlan
import Midfall.Proofs.Coverage.Sections.QuotientSize
import Midfall.Proofs.Quotient.Chunks

/-!
# Midfall.Proofs.Coverage.Sections.QuotientInput: the readable conditions give the planner's

## Purpose
The supported class (`Midfall/Spec/Supported.lean`) states its conditions on the quotient in two
parts: the readable one, `QuotientReadable` (with `KeyFits`, `size` and the others), and the
compiler's own tests, `Gen.CompilerAccepts`. The planner's proofs speak of its condition
`Gen.QuotientSupported` (`QuotientOk` for the interpreter, `DirectOk` for the direct quotient).
This file proves that the two parts give it. It also proves that the readable restatements of two
planner tests are the tests (`keyFits_iff`, `firstRun_of`). Layer: coverage.

## Main definitions
None.

## Main statements
* `keyFits_iff`: `KeyFits` is the planner's list of named tests `keyChecks`.
* `firstRun_of`: the field `firstRun` in the form that `BuildOf.sized` takes.
* `lowerN_ok`, `lower_ok`: **an expression that can be read is lowered** at the addresses of a
  plan, for the emitter and for the bytecode compiler.
* `gateIds_ok`, `countsOf_ok`: the gates and the other identities can be read and counted.
* `compilable_ok`: the compiler's own test passes.
* `quotientOk_of`, `directOk_of`: the two conditions of the planner.
* `quotientSupported_of`: **a supported input satisfies the planner's condition on the quotient.**

## Proof strategy
The plan lists, for its evaluations, every advice query, every query of a fixed column that holds no
simple selector, and every query of the committed instance column; its challenges are those of all
phases (`ProtocolPlan.ofKey`). A query that names the key's query (`namesQuery`) is one of these, so
it has an address, and `lowerN` succeeds by induction on the expression. The rest are counts: the
identities are at most twice the key's terms and one more, which `size` bounds. The tests of the
program's gates (`CompilerOk`) are about the gates that the generator's forms leave to the program
(`programGates`), which are those that `compilable` tests.

## Assumptions
None.

## Not covered
The converse: the readable conditions and the compiler's tests are not necessary.

## References
`Midfall/Spec/Quotient.lean`, `Midfall/Gen/Plan/Compiler.lean`,
`Midfall/Gen/Plan/Quotient/Condition.lean`, `Midfall/Gen/Plan/Direct/Condition.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientInput
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2 Midfall.Spec
open Midfall.Proofs.Quotient Midfall.Reference Midfall.Assumptions
open Midfall.Proofs.Coverage.QuotientPlan (mapM_total)

-- The derived comparisons of columns are equality.
deriving instance ReflBEq, LawfulBEq for Phase
deriving instance ReflBEq, LawfulBEq for Advice
deriving instance ReflBEq, LawfulBEq for Any
deriving instance ReflBEq, LawfulBEq for Column

/-! ### Two tests of the planner, restated -/

/-- **The readable conditions on the parts of the key are the planner's named tests.** -/
theorem keyFits_iff {I : GenInput} : KeyFits I ↔ ∀ c ∈ keyChecks I, c.2 = true := by
  -- Strategy: the list of tests, unfolded, is the structure's fields; one test has two of them.
  simp only [keyChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    decide_eq_true_eq, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, Array.size_append]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- **The field `firstRun` in the planner's words**: a challenge of the first phase is a non-empty
    list of challenges of phase 0. -/
theorem firstRun_of {I : GenInput} (h : I.ni ≤ firstRunInputs ∨ I.vk.cs.phases.length ≤ 1 ∨
    ∃ i < I.vk.cs.numChallenges, I.vk.cs.challengePhase[i]?.map (·.val) = some 0) :
    I.ni ≤ 67 ∨ I.vk.cs.phases.length ≤ 1 ∨ phaseChallenges I.vk.cs ⟨0⟩ ≠ [] := by
  -- Strategy: the challenge `i` passes the filter of `phaseChallenges`, so the list is not empty.
  rcases h with h | h | ⟨i, hi, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr fun he => ?_)
    have := List.filter_eq_nil_iff.1 he i (List.mem_range.2 hi)
    simp [h] at this

/-! ### The addresses of a plan -/

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan}

/-- An evaluation that the plan lists has an address. -/
theorem evalPtr?_some {s : CommitSlot} {r : Int} (h : (s, r) ∈ p.protocol.evals) :
    ∃ a, p.evalPtr? s r = some a := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 h)
  exact ⟨p.evalPtr i, by simp only [Plan.evalPtr?, ProtocolPlan.evalIndex, hi, Option.map_some]⟩

/-- **A query of a fixed column without a simple selector has an address.** -/
theorem fixed_some (hC : Checked I q p) {c : Nat} {r : Int}
    (hm : (c, r) ∈ queryKeys I.vk.cs.fixedQueries) (hs : I.vk.cs.hasSimpleSelectorCol c = false) :
    ∃ a, p.qLayout.fixed c r = some a := by
  refine evalPtr?_some ?_
  have h1 : (c, r) ∈ (ProtocolPlan.ofKey I.vk (Features.of I.render)).fixedQueries :=
    List.mem_filter.2 ⟨hm, by simp [hs]⟩
  rw [hC.protocol]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h1, rfl⟩)))))

/-- **An advice query has an address.** -/
theorem advice_some (hC : Checked I q p) {c : Nat} {r : Int}
    (hm : (c, r) ∈ queryKeys I.vk.cs.adviceQueries) : ∃ a, p.qLayout.advice c r = some a := by
  refine evalPtr?_some ?_
  have h1 : (c, r) ∈ (ProtocolPlan.ofKey I.vk (Features.of I.render)).adviceQueries := hm
  rw [hC.protocol]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨_, h1, rfl⟩))))))

/-- **A query of the committed instance column has an address.** -/
theorem committed_some (hC : Checked I q p) {c : Nat} {r : Int}
    (hm : (c, r) ∈ queryKeys I.vk.cs.instanceQueries) (hc : c < 1) :
    ∃ a, p.qLayout.committed c r = some a := by
  refine evalPtr?_some ?_
  have h1 : (c, r) ∈ (ProtocolPlan.ofKey I.vk (Features.of I.render)).instanceQueries :=
    List.mem_filter.2 ⟨hm, decide_eq_true hc⟩
  rw [hC.protocol]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, h1, rfl⟩))))))

/-- **A challenge that the key declares has an address**: it is a challenge of a phase. -/
theorem challenge_some (hC : Checked I q p) {j : Nat} (hj : j < I.vk.cs.numChallenges) :
    ∃ a, p.qLayout.challenge j = some a := by
  -- Strategy: the challenge's phase `ph` exists (`Checked.challenges`), so `j` is in the list of
  -- the challenges of `ph`, and has a position in the list of all of them.
  have hs : j < I.vk.cs.challengePhase.size := by rw [hC.key.challengePhases]; exact hj
  have hph := hC.challenges _ (Array.getElem_mem hs)
  have h1 : j ∈ (ProtocolPlan.ofKey I.vk (Features.of I.render)).challengePhases.flatten := by
    refine List.mem_flatten.2 ⟨phaseChallenges I.vk.cs ⟨I.vk.cs.challengePhase[j].val⟩,
      List.mem_map.2 ⟨⟨I.vk.cs.challengePhase[j].val⟩, ?_, rfl⟩, ?_⟩
    · simp only [ConstraintSystem.phases, List.length_map, List.length_range] at hph
      exact List.mem_map.2 ⟨_, List.mem_range.2 hph, rfl⟩
    · refine List.mem_filter.2 ⟨List.mem_range.2 hj, ?_⟩
      simp [Array.getElem?_eq_getElem hs]
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 h1)
  refine ⟨p.addresses.challengeMptr + 32 * i, ?_⟩
  show (p.protocol.challengePhases.flatten.idxOf? j).map
    (fun i => p.addresses.challengeMptr + 32 * i) = _
  rw [hC.protocol, hi]; rfl

/-! ### Expressions that can be read are lowered -/

/-- `namesQuery` is the generator's test `isQuery`. -/
theorem namesQuery_eq (qs : Array (Column × Rotation)) (idx : Option Nat) (col : Nat)
    (rot : Rotation) : namesQuery qs idx col rot = isQuery qs idx col rot := by
  unfold namesQuery isQuery
  cases idx with
  | none => rfl
  | some i => cases qs[i]? <;> rfl

/-- A query that names the key's query is one of the key's pairs of column and rotation. -/
theorem mem_of_isQuery {qs : Array (Column × Rotation)} {idx : Option Nat} {col : Nat}
    {rot : Rotation} (h : isQuery qs idx col rot = true) : (col, rot.int) ∈ queryKeys qs := by
  -- Strategy: the query at the index is a member of the list, with this column and rotation.
  unfold isQuery at h
  cases idx with
  | none => cases h
  | some i =>
    simp only at h
    cases hq : qs[i]? with
    | none => rw [hq] at h; cases h
    | some x =>
      rw [hq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine List.mem_map.2 ⟨x, Array.mem_toList_iff.2 (Array.mem_of_getElem? hq), ?_⟩
      rw [h.1, h.2]

/-- **An expression that can be read is lowered** at the addresses of a plan of its key.
    By induction on the expression: each query and challenge has its address. -/
theorem lowerN_ok (hC : Checked I q p) :
    ∀ {e : Expression (Fr r)}, e.readable I.vk.cs = true →
      ∃ x, lowerN I.vk.cs p.qLayout e = .ok x := by
  -- Strategy: induction on the expression. A query of a fixed column with a simple selector is
  -- a selector, and a query of the public instance column has a named word; every other query and
  -- every challenge has an address (`fixed_some`, `advice_some`, `committed_some`,
  -- `challenge_some`).
  intro e he
  induction e with
  | constant c => exact ⟨_, rfl⟩
  | selector s => cases he
  | fixed q' =>
    simp only [Expression.readable, namesQuery_eq] at he
    simp only [lowerN, queryN, he, ↓reduceIte, evalWord]
    split
    · exact ⟨_, rfl⟩
    · next hs =>
      obtain ⟨a, ha⟩ := fixed_some hC (mem_of_isQuery he) (by simpa using hs)
      rw [ha]; exact ⟨_, rfl⟩
  | advice q' =>
    simp only [Expression.readable, namesQuery_eq] at he
    simp only [lowerN, queryN, he, ↓reduceIte, evalWord]
    obtain ⟨a, ha⟩ := advice_some hC (mem_of_isQuery he)
    rw [ha]; exact ⟨_, rfl⟩
  | «instance» q' =>
    simp only [Expression.readable, namesQuery_eq] at he
    simp only [lowerN, queryN, he, ↓reduceIte, evalWord]
    split
    · next hc =>
      obtain ⟨a, ha⟩ := committed_some hC (mem_of_isQuery he) hc
      rw [ha]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | challenge c =>
    simp only [Expression.readable, decide_eq_true_eq] at he
    obtain ⟨a, ha⟩ := challenge_some hC he
    simp only [lowerN, queryN, ↓reduceIte, evalWord, ha]; exact ⟨_, rfl⟩
  | negated a ih | scaled a c ih =>
    simp only [Expression.readable] at he
    obtain ⟨x, hx⟩ := ih he
    simp only [lowerN, hx]; exact ⟨_, rfl⟩
  | sum a b iha ihb | product a b iha ihb =>
    simp only [Expression.readable, Bool.and_eq_true] at he
    obtain ⟨x, hx⟩ := iha he.1
    obtain ⟨y, hy⟩ := ihb he.2
    simp only [lowerN, hx, hy]; exact ⟨_, rfl⟩

/-- The same for the bytecode compiler's lowering, which is `lowerN` with the columns forgotten. -/
theorem lower_ok (hC : Checked I q p) {e : Expression (Fr r)} (he : e.readable I.vk.cs = true) :
    ∃ x, lower I.vk.cs p.qLayout e = .ok x := by
  obtain ⟨x, hx⟩ := lowerN_ok hC he
  exact ⟨_, lower_of_lowerN hx⟩

end

/-! ### The gates -/

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan}

/-- A gate polynomial is a polynomial of the quotient. -/
theorem gate_mem {G : Gate (Fr r)} (hG : G ∈ I.vk.cs.gates.toList) {e : Expression (Fr r)}
    (he : e ∈ G.polys.toList) : e ∈ quotientPolys I.vk.cs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨G, hG, he⟩))

/-- **A gate whose selector is in a column of simple selectors has a target.** -/
theorem targetOf_ok {cs : ConstraintSystem (Fr r)} {G : Gate (Fr r)}
    (h : ∀ s ∈ firstSimple G, s.index ∈ simpleSelectorColumns cs) :
    ∃ t, targetOf (selectorCols cs) G = .ok t := by
  -- Strategy: without a selector the target is the main accumulator; with one, its column is in
  -- the list of the buckets, so it has a position there.
  unfold targetOf
  cases hf : G.queriedSelectors.toList.find? (·.isSimple) with
  | none => exact ⟨_, rfl⟩
  | some s =>
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 (h s hf))
    simp only [selectorCols, simpleSelectorColumns] at hi ⊢
    rw [hi]; exact ⟨_, rfl⟩

/-- **The gates can be read**, at the addresses of a plan. -/
theorem gateIds_ok (hC : Checked I q p) (hR : QuotientReadable I) :
    ∃ gs, gateIds I.vk.cs p.qLayout = .ok gs := by
  -- Strategy: each gate has a target (`targetOf_ok`) and each of its polynomials is lowered
  -- (`lower_ok`), so both walks succeed (`mapM_total`).
  obtain ⟨gss, h⟩ := mapM_total (l := I.vk.cs.gates.toList)
      (f := gateIdsOf I.vk.cs p.qLayout) fun G hG => by
    obtain ⟨t, ht⟩ := targetOf_ok (hR.selectors G hG)
    obtain ⟨l, hl⟩ : ∃ l, (G.polys.toList.mapM fun e => do
        let x ← liftQ (lower I.vk.cs p.qLayout e)
        Except.ok ({ target := t, expr := x } : GateId r)) = .ok l :=
      mapM_total fun e he => by
        obtain ⟨x, hx⟩ := lower_ok hC (hR.readable e (gate_mem hG he))
        exact ⟨⟨t, x⟩, by simp only [liftQ, hx]; rfl⟩
    refine ⟨l, ?_⟩
    simp only [gateIdsOf, ht, bind, Except.bind]
    simpa only [bind, Except.bind] using hl
  exact ⟨_, by simp only [gateIds, h, bind, Except.bind]; rfl⟩

end

/-! ### The other identities -/

section
variable {I : GenInput} {q : QuotientSizes} {p : Plan}

/-- **The identities of the permutation, the lookups and the trash arguments can be counted.** -/
theorem countsOf_ok (hC : Checked I q p) : ∃ n, countsOf I.vk.cs I.vk.csDegree = .ok n := by
  -- Strategy: the degree is at least 3 (`degree_ge`), so the permutation is counted; every lookup
  -- is cut into chunks (`Checked.chunks`), so its chunks are counted (`chunkByDegree_ok`).
  have hd := degree_ge hC.degree
  obtain ⟨m, hm⟩ : ∃ m, permCount I.vk.csDegree I.vk.cs.permutation.columns.size = .ok m := by
    unfold permCount
    split
    · omega
    · split <;> exact ⟨_, rfl⟩
  obtain ⟨ls, hls⟩ := mapM_total (l := I.vk.cs.lookups.toList.zipIdx)
      (f := fun l => lookupCount I.vk.csDegree l.2 l.1) fun x hx => by
    obtain ⟨c, hc⟩ := hC.chunks x.1 (List.fst_mem_of_mem_zipIdx hx)
    refine ⟨c.inputExpressionChunks.size + 2, ?_⟩
    simp only [lookupCount, (chunkByDegree_ok hc).1]
  exact ⟨_, by simp only [countsOf, hm, hls, bind, Except.bind]; rfl⟩

/-- The selector and the tables of a lookup cut into chunks are the lookup's. -/
theorem chunk_fields {l : LogupBatchedArgument (Fr r)} {deg : Nat}
    {c : LogupChunkedArgument (Fr r)} (h : l.chunkByDegree deg = .ok c) :
    c.selector = l.selector ∧ c.tableExpressions = l.tableExpressions := by
  obtain ⟨n, -, h⟩ := bind_ok h
  obtain ⟨cs, -, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

/-- **The polynomials of the lookups and the trash arguments are polynomials of the quotient.** -/
theorem otherPolys_mem {e : Expression (Fr r)} (he : e ∈ otherPolys I.vk.cs I.vk.csDegree) :
    e ∈ quotientPolys I.vk.cs := by
  -- Strategy: an input of a chunk is an input of the lookup (`chunkByDegree_mem`); the selector
  -- and the tables of the chunked lookup are the lookup's (`chunk_fields`).
  unfold otherPolys at he
  unfold quotientPolys
  rcases List.mem_append.1 he with he | he
  · obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, ?_⟩))
    split at he
    · next c hc =>
      obtain ⟨h1, h2⟩ := chunk_fields hc
      rcases List.mem_append.1 he with he | he
      · obtain ⟨ins, hins, he⟩ := List.mem_flatMap.1 he
        obtain ⟨es, hes, he⟩ := List.mem_flatMap.1 he
        have := (chunkByDegree_mem hc es).1 ⟨ins, Array.mem_toList_iff.1 hins,
          Array.mem_toList_iff.1 hes⟩
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨es, Array.mem_toList_iff.2 this, he⟩))
      · rw [h1, h2] at he
        rcases List.mem_cons.1 he with he | he
        · exact he ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
    · cases he
  · exact List.mem_append_right _ he

/-- A column of the permutation is read in the current row: it has a query there. -/
theorem perm_query (hC : Checked I q p) {c : Column}
    (hc : c ∈ I.vk.cs.permutation.columns.toList) :
    ∃ x ∈ queriesOf I.vk.cs c.columnType, x.1 = c ∧ x.2.int = 0 := by
  -- Strategy: the planner's test is `PermutationRead` (`permQueried_iff`); a query equal to
  -- `(c, cur)` has the column `c` and the rotation 0.
  have h := Coverage.permQueried_iff.1 hC.permutation c hc
  obtain ⟨x, hx, he⟩ := List.any_eq_true.1 h
  obtain ⟨a, b⟩ := x
  have h2 : ((a == c) && (b == Rotation.cur)) = true := he
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  have h3 : (b.int == (0 : Int)) = true := h2.2
  exact ⟨(a, b), hx, h2.1, by simpa using h3⟩

/-- **Every column of the permutation has its evaluation** in the current row. -/
theorem columns_ok (hC : Checked I q p) {c : Column}
    (hc : c ∈ I.vk.cs.permutation.columns.toList) :
    (evalWord I.vk.cs p.qLayout (colKind c) c.index 0).toOption.isSome = true := by
  -- Strategy: the column has a query in the current row (`perm_query`); by its kind, that query
  -- has an address, or is a simple selector or the public instance column, which need none.
  obtain ⟨x, hx, h1, h2⟩ := perm_query hC hc
  have hm : ∀ {qs : Array (Column × Rotation)}, x ∈ qs.toList → (c.index, 0) ∈ queryKeys qs :=
    fun h => List.mem_map.2 ⟨x, h, by rw [h1, h2]⟩
  unfold colKind evalWord
  unfold queriesOf at hx
  split at hx
  · next a ha =>
    simp only [ha]
    obtain ⟨w, hw⟩ := advice_some hC (hm hx)
    rw [hw]; rfl
  · next ha =>
    simp only [ha]
    split
    · rfl
    · next hs =>
      obtain ⟨w, hw⟩ := fixed_some hC (hm hx) (by simpa using hs)
      rw [hw]; rfl
  · next ha =>
    simp only [ha]
    split
    · next hl =>
      obtain ⟨w, hw⟩ := committed_some hC (hm hx) hl
      rw [hw]; rfl
    · rfl

end

/-! ### The two conditions of the planner -/

section
variable {I : GenInput} {p : Plan}

/-- **The compiler's test passes** for the forms that the generator chooses: the gates can be read,
    the identities counted, at most 256 buckets and `2^16` identities, and the program's gates have
    a selector, proved instructions and at most 256 constants (`CompilerOk`). -/
theorem compilable_ok (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p) (hR : QuotientReadable I)
    (hvm : I.render.quotientLowering = .vm) (ha : 0 < I.vk.cs.numAdviceColumns)
    (hk : keySize I.vk ≤ maxKeySize)
    (hO : CompilerOk I.vk.cs I.vk.csDegree p.qWords) :
    compilable I.vk.cs I.vk.csDegree p.qWords.toQLayout (formsFor I.vk.cs p.qWords) = true := by
  -- Strategy: the two steps succeed; then each conjunct of `compilable` in turn. The gates that
  -- `compilable` tests are `programGates`, of which `CompilerOk` speaks.
  have hC := checked_of_plan hp
  obtain ⟨gs, hg⟩ := gateIds_ok hC hR
  obtain ⟨n, hn⟩ := countsOf_ok hC
  have hg' : gateIds I.vk.cs p.qWords.toQLayout = .ok gs := hg
  have hforms : formsFor I.vk.cs p.qWords =
      formsOf gs.length (listOf (chooseNative gs (listOf (gateExprs I.vk.cs p.qWords)))) := by
    simp only [formsFor, hg', listOf]
  have hprog : inCode (formsFor I.vk.cs p.qWords) gs = programGates I.vk.cs p.qWords := by
    simp only [programGates, hg', listOf]
  have hF := formsOf_ok gs.length (listOf (chooseNative gs (listOf (gateExprs I.vk.cs p.qWords))))
  rw [← hforms] at hF
  have hd := degree_ge hC.degree
  have hl := gateIds_len hg
  have hc := counts_le hn
  have hb := hR.buckets hvm
  rw [hC.key.selectors] at hb
  unfold compilable
  rw [hg', hn]
  simp only [hprog, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hF.1.symm, hF.2⟩, hb⟩, ?_⟩, fun g hm => ⟨hO.selector g hm, hO.proved g hm⟩⟩,
    hO.consts⟩
  simp only [keySize, keyTerms, maxKeySize] at hk
  omega

/-- **The planner's condition for the interpreter.** -/
theorem quotientOk_of (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p) (hR : QuotientReadable I)
    (hvm : I.render.quotientLowering = .vm) (ha : 0 < I.vk.cs.numAdviceColumns)
    (hk : keySize I.vk ≤ maxKeySize)
    (hO : CompilerOk I.vk.cs I.vk.csDegree p.qWords) :
    QuotientOk I.vk.cs I.vk.csDegree p.qWords := by
  -- Strategy: `compiles` is `compilable_ok`; `emits`, `names` and `range` are the compiler's
  -- tests; `others` and `columns` are readable.
  have hC := checked_of_plan hp
  refine ⟨compilable_ok hp hR hvm ha hk hO, hO.emits, hO.names, hO.range,
    fun e he => ?_, fun c hc => columns_ok hC hc⟩
  · obtain ⟨x, hx⟩ := lowerN_ok hC (hR.readable e (otherPolys_mem he))
    rw [show lowerN I.vk.cs p.qWords.toQLayout e = .ok x from hx]; rfl

/-- **The program of the direct quotient is computed**, at the addresses of a plan. -/
theorem program_ok (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p) (hR : QuotientReadable I) :
    (Direct.program I.vk.cs p.qWords.toQLayout I.vk.csDegree).toOption.isSome = true := by
  -- Strategy: as `gateIds_ok`, with the emitter's lowering (`lowerN_ok`), and the counts.
  have hC := checked_of_plan hp
  obtain ⟨n, hn⟩ := countsOf_ok hC
  obtain ⟨gss, h⟩ := mapM_total (l := I.vk.cs.gates.toList.zipIdx) (f := fun g => do
      let t ← targetOf (selectorCols I.vk.cs) g.1
      g.1.polys.toList.zipIdx.mapM fun e => do
        .ok (g.2, e.2, g.1, t, ← liftQ (lowerN I.vk.cs p.qWords.toQLayout e.1))) fun G hG => by
    have hG' := List.fst_mem_of_mem_zipIdx hG
    obtain ⟨t, ht⟩ := targetOf_ok (hR.selectors G.1 hG')
    obtain ⟨l, hl⟩ := mapM_total (l := G.1.polys.toList.zipIdx) (f := fun e => do
        .ok (G.2, e.2, G.1, t, ← liftQ (lowerN I.vk.cs p.qWords.toQLayout e.1))) fun e he => by
      obtain ⟨y, hy⟩ := lowerN_ok hC (hR.readable e.1 (gate_mem hG'
        (List.fst_mem_of_mem_zipIdx he)))
      have hy' : lowerN I.vk.cs p.qWords.toQLayout e.1 = .ok y := hy
      exact ⟨_, by simp only [liftQ, hy']; rfl⟩
    refine ⟨l, ?_⟩
    simp only [ht, bind, Except.bind]
    simpa only [bind, Except.bind] using hl
  simp only [bind, Except.bind] at h
  simp only [Direct.program, Direct.gatePolys, bind, Except.bind, h, hn]
  rfl

/-- **The planner's condition for the direct quotient.** -/
theorem directOk_of (hp : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p) (hR : QuotientReadable I)
    (hO : Direct.RoomOk I.vk.cs I.vk.csDegree p.qWords) :
    Direct.DirectOk I.vk.cs I.vk.csDegree p.qWords := by
  have hC := checked_of_plan hp
  refine ⟨program_ok hp hR, hO.room, fun e he => ?_, fun c hc => columns_ok hC hc⟩
  obtain ⟨x, hx⟩ := lowerN_ok hC (hR.readable e (otherPolys_mem he))
  rw [show lowerN I.vk.cs p.qWords.toQLayout e = .ok x from hx]; rfl

end

/-- **A supported input satisfies the planner's condition on the quotient**: the readable field
    `quotient` and the compiler's field `compiler` give `QuotientOk` or `DirectOk`, whichever the
    input asks for, at the addresses of its first plan. -/
theorem quotientSupported_of {I : GenInput} (hS : Supported I) : QuotientSupported I := by
  -- Strategy: by the option, `quotientOk_of` or `directOk_of`, for the plan of the condition.
  unfold QuotientSupported
  have hO := hS.compiler
  unfold CompilerAccepts at hO
  cases hm : I.render.quotientLowering with
  | vm =>
    intro p hp
    have := hO p hp
    rw [hm] at this
    exact quotientOk_of hp hS.quotient hm hS.advice hS.size this
  | direct =>
    intro p hp
    have := hO p hp
    rw [hm] at this
    exact directOk_of hp hS.quotient this

end Midfall.Proofs.Coverage.QuotientInput
