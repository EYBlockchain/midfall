import Midfall.Proofs.Algebra.Stages.Quotient.LookupEval

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupPlan: the planned lookups are the key's

## Purpose
The lookup body is printed from the planner's list of lookups; the typed block walks the lookups of
the key, cut into chunks as the Reference cuts them. This file proves that the two lists correspond,
that the tables are large enough and the helpers declared, and that there are as many identities as
the compiler counted. Layer: algebra (SPEC §10).

## Main definitions
* `LkPlanned`: what the planner computed for one lookup.

## Main statements
* `rustChunks_go`, `chunkByDegree_ok`: the number of chunks is the one that `num_chunks` counts, and
  no chunk is empty.
* `lookupEvals_mem`: the proof has the evaluations of every lookup.
* `QSetting.helpersIn`: the helpers that the block's lines call are in the table of functions.
* `planHelpers_eq`, `lookups_get`: the planned lookups by number.
* `LkPlanned.rel`: a planned lookup and the evaluations of its number are related by `LkRel`.
* `lkRels`: **every planned lookup is one of the Reference's.**
* `lk_sizes`: the tables have room for every chunk, and the helpers are declared.
  `lookupIds_length`: the number of identities.

## Proof strategy
Everything goes by the number `i` of a lookup. The planner's list is a `mapM` over the key's lookups
with their words, so its entry `i` comes from lookup `i` (`mapM_ok`); so do the evaluations, whose
names carry the number `i`. The number of helpers is the same on all sides because all sides call
`chunkByDegree`. An address is that of the evaluation by the evaluation's name, which the plan lists
(`lookupEvals_mem`).

## Assumptions
None.

## Not covered
The code: the other files of this folder.

## References
`Midfall/Gen/Plan/Quotient/{Plans,Parts,Program}.lean`, `Midfall/Gen/Plan/{Protocol,Blocks}.lean`;
`proofs/src/plonk/logup.rs:223-338`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Reference.Schedule (helperCount helperCounts)
open Midfall.Gen (Plan QuotientBlock ProtocolPlan)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### How the inputs of a lookup are cut -/

/-- **Rust's `chunks(n)`**: as many pieces as the rounded-up quotient, and none is empty. -/
theorem rustChunks_go {α : Type} {n : Nat} (hn : 0 < n) : ∀ (fuel : Nat) (xs : Array α)
    (acc : Array (Array α)), xs.size ≤ n * fuel → (∀ c ∈ acc, c.size ≠ 0) →
    (rustChunks.go fuel n xs acc).size = acc.size + divCeil xs.size n ∧
      ∀ c ∈ rustChunks.go fuel n xs acc, c.size ≠ 0
  | 0, xs, acc, h, ha => by
      have h0 : xs.size = 0 := by simpa using h
      rw [rustChunks.go, h0, divCeil, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
      exact ⟨rfl, ha⟩
  | fuel + 1, xs, acc, h, ha => by
      rw [rustChunks.go]
      split
      · next h0 =>
        rw [h0, divCeil, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
        exact ⟨rfl, ha⟩
      · next h0 =>
        have h1 : (xs.drop n).size = xs.size - n := by simp
        have h2 : (xs.take n).size = min n xs.size := by simp
        obtain ⟨h3, h4⟩ := rustChunks_go hn fuel (xs.drop n) (acc.push (xs.take n))
          (by rw [h1]; rw [Nat.mul_succ] at h; omega) fun c hc => by
            rcases Array.mem_push.1 hc with hc | rfl
            · exact ha c hc
            · omega
        refine ⟨?_, h4⟩
        rw [h3, h1, Array.size_push, Nat.add_assoc, divCeil, divCeil]
        congr 1
        by_cases h5 : n ≤ xs.size
        · rw [show xs.size + n - 1 = xs.size - n + n - 1 + n by omega, Nat.add_div_right _ hn,
            Nat.add_comm]
        · rw [show xs.size - n + n - 1 = n - 1 by omega, Nat.div_eq_of_lt (by omega),
            show xs.size + n - 1 = xs.size - 1 + n by omega, Nat.add_div_right _ hn,
            Nat.div_eq_of_lt (by omega)]

/-- **A lookup that is cut into chunks**: the number of chunks is the one that Rust's `num_chunks`
    counts, no chunk is empty, and the table and the selector are the lookup's. -/
theorem chunkByDegree_ok {F : Type} {l : LogupBatchedArgument F} {deg : Nat}
    {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) :
    l.numChunks deg = .ok c.inputExpressionChunks.size ∧
      ∀ x ∈ c.inputExpressionChunks, x.size ≠ 0 := by
  obtain ⟨n, h1, h⟩ := bind_ok h
  obtain ⟨cs, h2, h⟩ := bind_ok h
  cases h
  unfold rustChunks at h2
  split at h2
  · cases h2
  · next hn =>
    cases h2
    obtain ⟨h3, h4⟩ := rustChunks_go (by omega) _ l.inputExpressions #[]
      (Nat.lt_mul_div_succ _ (by omega : 0 < n)).le (by simp)
    refine ⟨?_, h4⟩
    rw [LogupBatchedArgument.numChunks, h1]
    simp only [bind, Except.bind, hn, ite_false, pure, Except.pure, h3]
    simp

/-! ### The names of a lookup's evaluations -/

/-- **The proof has the evaluations of every lookup**: the multiplicities, the helpers, the running
    sum at two rows. -/
theorem lookupEvals_mem : ∀ (ns : List Nat) (l i : Nat) (h : i < ns.length),
    (CommitSlot.lookupM 0 (l + i), (0 : Int)) ∈ ProtocolPlan.lookupEvals l ns ∧
      (∀ j < ns[i], (CommitSlot.lookupHelper 0 (l + i) j, (0 : Int)) ∈
        ProtocolPlan.lookupEvals l ns) ∧
      (CommitSlot.lookupAcc 0 (l + i), (0 : Int)) ∈ ProtocolPlan.lookupEvals l ns ∧
      (CommitSlot.lookupAcc 0 (l + i), (1 : Int)) ∈ ProtocolPlan.lookupEvals l ns
  | [], l, i, h => by simp at h
  | n :: ns, l, 0, h => by
      simp only [ProtocolPlan.lookupEvals, Nat.add_zero, List.mem_append, List.getElem_cons_zero]
      exact ⟨by simp, fun j hj => .inl (.inl (.inr (List.mem_map.2 ⟨j, by simpa using hj, rfl⟩))),
        by simp, by simp⟩
  | n :: ns, l, i + 1, h => by
      obtain ⟨h1, h2, h3, h4⟩ := lookupEvals_mem ns (l + 1) i (by simpa using h)
      rw [show l + 1 + i = l + (i + 1) by omega] at h1 h2 h3 h4
      simp only [ProtocolPlan.lookupEvals, List.mem_append, List.getElem_cons_succ]
      exact ⟨.inr h1, fun j hj => .inr (h2 j hj), .inr h3, .inr h4⟩

section Planned
variable {G : Type} {C : Ctx} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock}
  {D : QSteps} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The plan of the generated bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- **The helpers that the block's generated lines call are in the table of functions.** -/
theorem QSetting.helpersIn (S : QSetting C p vk Q D) :
    HelpersIn C (QParts.lines Q.parts D.program.natives) := by
  have h := S.helpers
  rw [S.parts.helpers] at h
  exact h

/-- The number of helpers that the plan has for each lookup. -/
theorem planHelpers_eq (S : QPlanned p vk Q D) :
    p.protocol.helpers = vk.cs.lookups.toList.map (helperCount vk.csDegree) := by
  obtain ⟨I, z, h⟩ := S.plan
  have hc : I.vk.cs = vk.cs := by rw [← plan_input h, S.cs]
  have hd : I.vk.csDegree = vk.csDegree := by rw [← plan_input h, S.deg]
  obtain ⟨P, S', h1, -, rfl⟩ := plan_eq h
  obtain ⟨-, -, h1⟩ := bind_ok h1
  obtain ⟨-, -, h1⟩ := bind_ok h1
  dsimp only at h1
  split at h1
  · cases h1
  · cases h1
    change helperCounts I.vk = _
    rw [helperCounts, hc, hd]

/-- What the planner computed for one lookup `l`, with the words `w`. -/
structure LkPlanned (p : Plan) (cs : ConstraintSystem (Fr r)) (deg : Nat)
    (l : LogupBatchedArgument (Fr r)) (w : Nat × List Nat × Nat × Nat) (q : LookupPlan)
    (c : LogupChunkedArgument (Fr r)) : Prop where
  /-- The lookup is cut into chunks. -/
  cut : l.chunkByDegree deg = .ok c
  /-- The words. -/
  words : q.m = .at w.1 ∧ q.hs = w.2.1.map .at ∧ q.z = .at w.2.2.1 ∧ q.zNext = .at w.2.2.2
  /-- The inputs. -/
  chunks : c.inputExpressionChunks.toList.mapM (fun ins =>
    ins.toList.mapM (lowerAll cs p.qWords)) = .ok q.chunks
  /-- One helper for each chunk. -/
  size : w.2.1.length = q.chunks.length
  /-- The table. -/
  table : lowerAll cs p.qWords c.tableExpressions = .ok q.table
  /-- The selector. -/
  selector : liftQ (lowerN cs p.qWords.toQLayout c.selector) = .ok q.selector

/-- **When the planner makes a plan for a lookup, each of its steps succeeded.** -/
theorem lookupPlan_ok {cs : ConstraintSystem (Fr r)} {deg i : Nat}
    {l : LogupBatchedArgument (Fr r)} {w : Nat × List Nat × Nat × Nat} {q : LookupPlan}
    (h : lookupPlan cs deg p.qWords i l w = .ok q) : ∃ c, LkPlanned p cs deg l w q c := by
  unfold lookupPlan at h
  dsimp only at h
  split at h
  · next c h1 =>
    obtain ⟨c', h0, h⟩ := bind_ok h
    cases h0
    obtain ⟨chunks, h2, h⟩ := bind_ok h
    split at h
    · cases h
    next h3 =>
    obtain ⟨t, h4, h⟩ := bind_ok h
    obtain ⟨s, h5, h⟩ := bind_ok h
    cases h
    exact ⟨c, h1, ⟨rfl, rfl, rfl, rfl⟩, h2, not_not.1 h3, h4, h5⟩
  · cases h

/-- **The planned lookups, by number**: as many as the key has, each with its words and with the
    chunks that the Reference works with. -/
theorem lookups_get (S : QPlanned p vk Q D) :
    ∃ cs : List (LogupChunkedArgument (Fr r)), chunkedT vk.cs vk.csDegree = cs ∧
      D.lookups.length = vk.cs.lookups.toList.length ∧ cs.length = vk.cs.lookups.toList.length ∧
      p.lookupPtrs.length = vk.cs.lookups.toList.length ∧
      ∀ i (h : i < vk.cs.lookups.toList.length) (h1 : i < D.lookups.length) (h2 : i < cs.length)
        (h3 : i < p.lookupPtrs.length),
        LkPlanned p vk.cs vk.csDegree vk.cs.lookups.toList[i] p.lookupPtrs[i] D.lookups[i]
          cs[i] := by
  -- Strategy: entry `i` of a successful `mapM` comes from entry `i` of its argument.
  have hD := S.parts.lookups
  rw [S.cs, S.deg] at hD
  unfold lookupPlans at hD
  dsimp only at hD
  split at hD
  · cases hD
  next hlen =>
  have hlen : p.lookupPtrs.length = vk.cs.lookups.toList.length := not_not.1 hlen
  have hF := mapM_ok hD
  have hl : D.lookups.length = vk.cs.lookups.toList.length := by
    rw [← hF.length_eq]; simp [Plan.qWords, hlen]
  have hg : ∀ i (h : i < vk.cs.lookups.toList.length), ∃ c, LkPlanned p vk.cs vk.csDegree
      vk.cs.lookups.toList[i] (p.lookupPtrs[i]'(hlen ▸ h)) (D.lookups[i]'(hl ▸ h)) c := by
    intro i h
    have h1 := (List.forall₂_iff_get.1 hF).2 i (by simp [Plan.qWords, hlen]; simpa using h)
      (hl ▸ h)
    simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_zip] at h1
    exact lookupPlan_ok h1
  -- the chunks, as the Reference computes them
  choose c hc using hg
  let cs := List.ofFn fun i : Fin vk.cs.lookups.toList.length => c i.1 i.2
  have hcs : cs.length = vk.cs.lookups.toList.length := by simp [cs]
  have h1 : List.Forall₂ (fun l c => l.chunkByDegree vk.csDegree = .ok c)
      vk.cs.lookups.toList cs :=
    List.forall₂_iff_get.2 ⟨hcs.symm, fun i h _ => by simpa [cs] using (hc i h).cut⟩
  exact ⟨cs, by rw [chunkedT, mapExceptArray_ok h1]; rfl, hl, hcs, hlen, fun i h _ _ _ => by
    simpa [cs] using hc i h⟩

/-- **The evaluations of lookup `i`** in the values of the identities. -/
theorem lookups_vals (S : QPlanned p vk Q D) {i : Nat}
    (h : i < vk.cs.lookups.toList.length) : (vals).lookups.toList[i]? =
      some (lookupEvalsOf p.protocol rd i (helperCount vk.csDegree vk.cs.lookups.toList[i])) := by
  have h1 : p.protocol.helpers[i]? = some (helperCount vk.csDegree vk.cs.lookups.toList[i]) := by
    rw [planHelpers_eq S, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
  simp only [idInOf, List.toList_toArray, List.getElem?_mapIdx, h1, Option.map_some]

/-- The number of the lookups' evaluations. -/
theorem lookups_vals_length (S : QPlanned p vk Q D) :
    (vals).lookups.toList.length = vk.cs.lookups.toList.length := by
  simp [idInOf, planHelpers_eq S]

/-- **A planned lookup, in a store with the inputs**: its words are the evaluations of lookup `i`.
    -/
theorem LkPlanned.rel (S : QPlanned p vk Q D) {i : Nat} (h : i < vk.cs.lookups.toList.length)
    (h3 : i < p.lookupPtrs.length) {q : LookupPlan} {c : LogupChunkedArgument (Fr r)}
    (L : LkPlanned p vk.cs vk.csDegree vk.cs.lookups.toList[i] p.lookupPtrs[i] q c) {σ : Store}
    (hi : inputs σ) : LkRel p vk.cs q c
      (lookupEvalsOf p.protocol rd i (helperCount vk.csDegree vk.cs.lookups.toList[i])) σ := by
  -- Strategy: the words of lookup `i` are the addresses of its evaluations by name, and the proof
  -- has an evaluation with each of these names.
  have h4 : i < p.protocol.helpers.length := by simpa [planHelpers_eq S] using h
  have h5 : p.protocol.helpers[i] = helperCount vk.csDegree vk.cs.lookups.toList[i] := by
    simp [planHelpers_eq S]
  obtain ⟨m1, m2, m3, m4⟩ := lookupEvals_mem p.protocol.helpers 0 i h4
  rw [Nat.zero_add] at m1 m2 m3 m4
  have hm : ∀ {x}, x ∈ ProtocolPlan.lookupEvals 0 p.protocol.helpers → x ∈ p.protocol.evals :=
    fun h => List.mem_append_left _ (List.mem_append_right _ h)
  have hw : p.lookupPtrs[i] = (p.evalAt (.lookupM 0 i) 0, (List.range p.protocol.helpers[i]).map
      fun j => p.evalAt (.lookupHelper 0 i j) 0, p.evalAt (.lookupAcc 0 i) 0,
      p.evalAt (.lookupAcc 0 i) 1) := by simp [Plan.lookupPtrs]
  obtain ⟨w1, w2, w3, w4⟩ := L.words
  have hs := L.size
  rw [hw] at w1 w2 w3 w4 hs
  obtain ⟨-, c2⟩ := chunkByDegree_ok L.cut
  refine ⟨?_, ?_, ?_, ?_, L.chunks, by rw [w2, List.length_map]; exact hs, fun x hx => ?_, L.table,
    L.selector⟩
  · rw [w1]; exact evalAt_read hi (hm m1)
  · rw [w2, ← h5]
    simp only [lookupEvalsOf, List.toList_toArray, List.map_map]
    exact List.map_congr_left fun j hj => evalAt_read hi (hm (m2 j (List.mem_range.1 hj)))
  · rw [w3]; exact evalAt_read hi (hm m3)
  · rw [w4]; exact evalAt_read hi (hm m4)
  · obtain ⟨y, hy, h6⟩ := forall₂_mem (mapM_ok L.chunks) x hx
    have h7 := (mapM_ok h6).length_eq
    rintro rfl
    exact c2 y (Array.mem_toList_iff.1 hy) (by simpa using h7)

/-- **Every planned lookup is one of the Reference's.**

    In words: there is a list of triples: a planned lookup, the evaluations of one lookup, a lookup
    of the key cut into chunks. Its first parts are the planner's list, in order; its other parts
    are the pairs that `lookupIds` walks, in order. In every store with the block's inputs the parts
    of a triple are related by `LkRel`: the plan's words hold the evaluations, its expressions are
    the lookup's, and no chunk is empty.

    What it does not say: anything about the code. That both lists have the length of the key's list
    is part of it: the planner refuses a plan where they differ.

    Used by `lookups_adds` (`Block.lean`). -/
theorem lkRels (S : QPlanned p vk Q D) :
    ∃ zs : List (LookupPlan × Logup.Evals (Fr r) × LogupChunkedArgument (Fr r)),
      zs.map (·.1) = D.lookups ∧
      zs.map (·.2) = (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree) ∧
      ∀ z ∈ zs, ∀ σ, inputs σ → LkRel p vk.cs z.1 z.2.2 z.2.1 σ := by
  -- Strategy: the list is the three lists side by side; entry `i` is `LkPlanned.rel`.
  obtain ⟨cs, h0, h1, h2, h3, hg⟩ := lookups_get S
  have h4 := lookups_vals_length (rd := rd) (lg := lg) S
  have h5 : ((vals).lookups.toList.zip cs).length = vk.cs.lookups.toList.length := by
    rw [List.length_zip, h4, h2, Nat.min_self]
  refine ⟨D.lookups.zip ((vals).lookups.toList.zip cs), List.map_fst_zip (by omega), by
    rw [h0]; exact List.map_snd_zip (by omega), fun z hz σ hσ => ?_⟩
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hz
  have hi : i < vk.cs.lookups.toList.length := by
    rw [List.length_zip, h5, h1, Nat.min_self] at hi'; exact hi'
  have L := hg i hi (h1 ▸ hi) (h2 ▸ hi) (h3 ▸ hi)
  have hv := lookups_vals (rd := rd) (lg := lg) S hi
  rw [List.getElem?_eq_getElem (h4 ▸ hi)] at hv
  rw [List.getElem_zip, List.getElem_zip, Option.some.inj hv]
  exact L.rel S hi (h3 ▸ hi) hσ

/-- **The lookups have as many identities as the compiler counted**: two for each lookup and one for
    each chunk.

    The compiler does not look at these identities. It counts them, with `num_chunks`, to know the
    powers of `y` that separate a gate from the end; the typed block has one value for each chunk of
    `chunk_by_degree`.

    Used by `counts_eq`. -/
theorem lookupIds_length (S : QPlanned p vk Q D)
    {n : Midfall.Gen.Quotient.Counts} (hn : countsOf vk.cs vk.csDegree = .ok n) :
    (lookupIds vals vk.cs vk.csDegree).length = n.lookup := by
  -- Strategy: both lists of numbers have one entry for each lookup; compare entry `i`.
  obtain ⟨cs, h0, h1, h2, h3, hg⟩ := lookups_get S
  have h4 := lookups_vals_length (rd := rd) (lg := lg) S
  obtain ⟨m, -, h⟩ := bind_ok hn
  obtain ⟨ls, h5, h⟩ := bind_ok h
  cases h
  have hF := mapM_ok h5
  rw [lookupIds, h0, List.length_flatMap]
  congr 1
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · rw [List.length_map, List.length_zip, h4, h2, Nat.min_self, ← hF.length_eq]; simp
  · have hi : i < vk.cs.lookups.toList.length := by simpa [h4, h2] using hi1
    have L := hg i hi (h1 ▸ hi) (h2 ▸ hi) (h3 ▸ hi)
    obtain ⟨c1, -⟩ := chunkByDegree_ok L.cut
    have hv := lookups_vals (rd := rd) (lg := lg) S hi
    rw [List.getElem?_eq_getElem (h4 ▸ hi)] at hv
    have h6 := (List.forall₂_iff_get.1 hF).2 i (by simpa using hi) hi2
    simp only [List.get_eq_getElem, List.getElem_zipIdx] at h6
    unfold lookupCount at h6
    rw [c1] at h6
    have h7 : helperCount vk.csDegree vk.cs.lookups.toList[i] =
        cs[i].inputExpressionChunks.size := by
      rw [helperCount, L.cut]; rfl
    rw [List.getElem_map, List.getElem_zip, Option.some.inj hv, ← Except.ok.inj h6, h7]
    simp [lookupVals, lookupEvalsOf]

/-- **The size of the tables, and the helpers.**

    In words: every chunk of a planned lookup has at most `maxParallel` inputs, the size that the
    body gives its tables; and the helpers that the lookup's lines call are in the table of
    functions, because the lookup is part of the block, whose helpers are declared
    (`QSetting.helpers`).

    Used by `lookups_adds`. -/
theorem lk_sizes (S : QSetting C p vk Q D) {l : LookupPlan}
    (hl : l ∈ D.lookups) : (∀ c ∈ l.chunks, c.length ≤ maxParallel D.lookups) ∧
      ∀ f ∈ Midfall.Gen.Quotient.helpersOf [lookupPC natP (maxParallel D.lookups) l],
        C.F.lookup f.name = some (PFn.sig f).2 := by
  -- Strategy: `maxParallel` is a maximum; the calls of a part are calls of the whole.
  constructor
  · intro c hc
    have h1 : c.length ∈ D.lookups.flatMap fun l => l.chunks.map List.length :=
      List.mem_flatMap.2 ⟨l, hl, List.mem_map_of_mem hc⟩
    rw [maxParallel]
    split
    · next h => rw [h] at h1; cases h1
    · next k ks h =>
      rw [h] at h1
      have hm : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
        intro l
        induction l with
        | nil => simp
        | cons b l ih =>
          intro a
          obtain ⟨h1, h2⟩ := ih (max a b)
          exact ⟨by simp only [List.foldl_cons]; omega,
            List.forall_mem_cons.2 ⟨by simp only [List.foldl_cons]; omega, h2⟩⟩
      rcases List.mem_cons.1 h1 with h2 | h2
      · rw [h2]; exact (hm ks k).1
      · exact (hm ks k).2 _ h2
  · have hh := (S.helpersIn).left.left.right
    have hn : Q.parts.native .lookup = lookupBodyPC natP D.lookups := by rw [S.parts.parts]; rfl
    have h6 : D.lookups.isEmpty = false := by
      cases h : D.lookups with
      | nil => rw [h] at hl; cases hl
      | cons _ _ => rfl
    rw [hn, lookupBodyPC, h6] at hh
    exact (HelpersIn.block hh).single (List.mem_append_right _ (List.mem_map_of_mem hl))

end Planned

end Midfall.Proofs.Algebra.Stages
