import Midfall.Proofs.Algebra.Stages.Quotient.PermCopy
import Midfall.Proofs.Algebra.Stages.Quotient.PermRef

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.PermTables: the five tables of the permutation's body

## Purpose
The body of the permutation argument reads its evaluations from five tables at the start of the
scratch memory: the columns' values, their permutation evaluations, the products at `x`, at `ωx`
and at `ω^last x`. This file proves that the tables hold the values of the typed argument. Layer:
algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `evalPtr_word`, `column_word`: the word of an evaluation, and of a column, by name.
* `last_entries`: the table at `ω^last x` has one entry for every product but the last.
* `permTables_sem`: **the five tables.**

## Proof strategy
`tables_copied` (`PermCopy.lean`) gives the words of the entries. Here the entries of the plan get
their values by name. A column's address comes from `evalWord`; it is the evaluation that the
Reference looks up for this column (`columnVal`, `columnEval_eq`). The other addresses are
`Plan.evalAt`, and their names are in the list of the evaluations.

## Assumptions
None.

## Not covered
That the addresses printed for the tables are the addresses of these slots: this is the coverage
layer. That the scratch has room for the tables: `QuotFacts`.

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust: `lowering/quotient.rs:1397-1451`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock ProtocolPlan)
open Midfall.Gen.Quotient hiding frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### The words of the evaluations -/

section Words
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock} {D : QSteps}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)} {σ : Store}

/-- The number that the plan finds for an evaluation is its place in the list. Used by
    `evalPtr_word` and `evalPtr_of_mem`. -/
theorem index_spec {s : CommitSlot} {rot : Int} {i : Nat}
    (h : p.protocol.evalIndex s rot = some i) :
    i < p.protocol.evals.length ∧ p.protocol.evals.idxOf (s, rot) = i :=
  List.findIdx?_eq_some_iff_findIdx_eq.1 h

/-- **The word of an evaluation, by its name.** If the plan has an address for the evaluation of `s`
    at the rotation `rot`, the word there is this evaluation. Used by `column_word`. -/
theorem evalPtr_word (h : QuotIn p (rd, lg) σ) {s : CommitSlot} {rot : Int} {a : Nat}
    (ha : p.evalPtr? s rot = some a) :
    σ (.mem "data" (datIx p a)) = wd (rd.evalNamed p.protocol s rot) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨h1, h2⟩ := index_spec hi
  rw [h.evals i h1, Reads.evalNamed, h2]

/-- An evaluation of the list has an address, and it is `evalAt`. Used by
    `last_entries`. -/
theorem evalPtr_of_mem {s : CommitSlot} {rot : Int} (h : (s, rot) ∈ p.protocol.evals) :
    p.evalPtr? s rot = some (p.evalAt s rot) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 h)
  obtain ⟨-, h2⟩ := index_spec (p := p) hi
  rw [Plan.evalPtr?, ProtocolPlan.evalIndex, hi, Plan.evalAt, h2]
  rfl

/-- **The word of a column.** In words: the entry that the planner makes for column `c` at the
    current row stands for the value that the Reference finds for `c` (`columnVal`). A simple
    selector has no evaluation and counts as 1; a public instance column has the word that the
    contract computed, a committed one has an evaluation of the proof. Used by `permTables_sem`. -/
theorem column_word (h : QuotIn p (rd, lg) σ) {c : Column} {v : CopyEntry}
    (hv : liftQ (evalWord vk.cs p.qLayout (colKind c) c.index 0) = .ok v) :
    entryW p.quotientMap.dataBase σ v = wd (columnVal p.protocol vk.cs rd lg c) := by
  have h1 : evalWord vk.cs p.qLayout (colKind c) c.index 0 = .ok v := by
    unfold liftQ Except.mapError at hv
    split at hv <;> cases hv
    assumption
  have hp : ∀ {s : CommitSlot} {w : CopyEntry},
      (match p.evalPtr? s 0 with
        | some a => Except.ok (ε := QError) (some (EvalWord.at a))
        | none => .error (.missingEval c.index 0)) = .ok w →
      entryW p.quotientMap.dataBase σ w = wd (rd.evalNamed p.protocol s 0) := by
    intro s w h2
    split at h2 <;> cases h2
    exact evalPtr_word h (by assumption)
  unfold colKind at h1
  unfold columnVal
  cases e : c.columnType with
  | advice a =>
    rw [e] at h1
    exact hp h1
  | fixed =>
    rw [e] at h1
    simp only [evalWord] at h1 ⊢
    split at h1
    · next hs => cases h1; rw [ite_eq_left hs, wd, ZMod.val_one]; rfl
    · next hs => rw [ite_eq_right hs]; exact hp h1
  | «instance» =>
    rw [e] at h1
    simp only [evalWord] at h1 ⊢
    split at h1
    · next hs => rw [ite_eq_left (show c.index < 1 from hs)]; exact hp h1
    · next hs => cases h1; rw [ite_eq_right (show ¬ c.index < 1 from hs)]; exact h.instEval

/-- **The evaluations of the products.** The list has product `i` at `x` and at `ωx`, and at
    `ω^last x` when it is not the last; no others. Used by `last_entries` and `permTables_sem`. -/
theorem perm_mem {i : Nat} {rot : Int} : (.permProduct 0 i, rot) ∈ p.protocol.evals ↔
    i < p.protocol.permSets ∧ (rot = 0 ∨ rot = 1 ∨
      i + 1 < p.protocol.permSets ∧ rot = -(p.protocol.rotationLast : Int)) := by
  simp [ProtocolPlan.evals, permEvals_eq, lookupEvals_eq, permNames, lookupEvalNames]
  constructor
  · rintro ⟨a, ha, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, rfl, h⟩⟩
    · exact ⟨ha, .inl h⟩
    · exact ⟨ha, .inr (.inl h)⟩
    · exact ⟨ha, .inr (.inr ⟨h1, h⟩)⟩
  · rintro ⟨ha, h | h | ⟨h1, h⟩⟩
    · exact ⟨i, ha, .inl ⟨rfl, h⟩⟩
    · exact ⟨i, ha, .inr (.inl ⟨rfl, h⟩)⟩
    · exact ⟨i, ha, .inr (.inr ⟨h1, rfl, h⟩)⟩

/-- The list has the permutation evaluation of every column. Used by `permTables_sem`. -/
theorem sigma_mem {i : Nat} (h : i < p.protocol.permColumns) :
    (.sigma i, 0) ∈ p.protocol.evals := by
  simp [ProtocolPlan.evals, h]

/-- **The table at `ω^last x` has one entry for every product but the last.** The plan makes an
    entry where an address is found; for the last product none is, because the rotation of the last
    usable row is negative. So this table ends below word `kDelta`, which another part of the body
    uses. Used by `permTables_sem`. -/
theorem last_entries (S : QPlanned p vk Q D) :
    (D.perm.zs.filterMap fun z => z.2.2.map some) =
      (List.range (p.protocol.permSets - 1)).map fun i => some (EvalWord.at
        (p.evalAt (.permProduct 0 i) (-(p.protocol.rotationLast : Int)))) := by
  have hr : 0 < p.protocol.rotationLast := by
    obtain ⟨vk', F, -, hP⟩ := S.protocol_eq
    rw [hP]; exact Nat.succ_pos _
  obtain ⟨vs, -, -, -, -, h5⟩ := S.perm_eq
  rw [h5]
  dsimp only
  rw [Plan.productPtrs, List.map_map, List.filterMap_map]
  have h1 : ∀ i, i + 1 < p.protocol.permSets →
      p.evalPtr? (.permProduct 0 i) (-(p.protocol.rotationLast : Int)) =
        some (p.evalAt (.permProduct 0 i) (-(p.protocol.rotationLast : Int))) := fun i hi =>
    evalPtr_of_mem (perm_mem.2 ⟨by omega, .inr (.inr ⟨hi, rfl⟩)⟩)
  have h2 : ∀ i, i + 1 = p.protocol.permSets →
      p.evalPtr? (.permProduct 0 i) (-(p.protocol.rotationLast : Int)) = none := fun i hi => by
    rw [Plan.evalPtr?, ProtocolPlan.evalIndex, List.idxOf?_eq_none_iff.2]
    · rfl
    · intro hm
      obtain ⟨-, h⟩ := perm_mem.1 hm
      omega
  rcases Nat.eq_zero_or_pos p.protocol.permSets with h0 | h0
  · simp [h0]
  · obtain ⟨m, hm⟩ : ∃ m, p.protocol.permSets = m + 1 := ⟨p.protocol.permSets - 1, by omega⟩
    rw [hm] at h1 h2 ⊢
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons_none (by simp [h2 m rfl]),
      List.filterMap_nil, List.append_nil, Nat.add_sub_cancel, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    simp [h1 i (by have := List.mem_range.1 hi; omega)]

end Words

/-! ### The five tables -/

section Tables
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {vk : VerifyingKey (Fr r) G}
  {Q : QuotientBlock} {D : QSteps} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block, in the store. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- The addresses for the native bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

/-- **The five tables.**

    In words: from the variables of the head and a store with the inputs, the lines that fill the
    tables end normally with the same variables; the five tables hold the values of the typed
    argument (`PermTabs`); only words of the stack region below `kDelta` have changed; and no
    identity is added. Used by `permBody_adds`.

    Strategy: `tables_copied` for the code; then each table by name, with `Copied.part`. -/
theorem permTables_sem (S : QSetting C p vk Q D) {V0 : Vars} :
    AddsBetween Q.cfg (stackPW D.perm.kDelta) inputs (PermTabs D.perm permA) rd.y []
      (· = permHead natP D.perm ++ V0) (· = permHead natP D.perm ++ V0)
      (semL C env ω (toACodeL (permTablesPC natP D.perm))) := by
  intro acc V σ hV hi ha
  subst hV
  obtain ⟨vs, h1, -, h3, -, h5⟩ := S.perm_eq
  have hz := permSizes (rd := rd) (lg := lg) S.toQPlanned
  have hl := last_entries S.toQPlanned
  have hzs : D.perm.zs = p.productPtrs.map fun z =>
      (.at z.1, .at z.2.1, z.2.2.map .at) := by rw [h5]
  have hss : D.perm.sigmas = p.sigmaPtrs.map .at := by rw [h5]
  have hvs : D.perm.vals = vs := by rw [h5]
  clear h5
  generalize D.perm = pp at *
  have hn : pp.n = p.protocol.permColumns := by rw [← hz.n]; simp [permArgOf, h3]
  have hs : pp.sigmas.length = pp.n := by rw [hn, hss]; simp [Plan.sigmaPtrs]
  have hm : pp.m = p.protocol.permSets := by rw [← hz.m]; simp [permArgOf, idInOf]
  -- the lengths of the tables, and where each starts
  have l1 : pp.vals.length = pp.n := rfl
  have l2 : pp.zs.length = pp.m := rfl
  have k1 : pp.kCur = 2 * pp.n := rfl
  have k2 : pp.kNext = pp.kCur + pp.m := rfl
  have k3 : pp.kLast = pp.kNext + pp.m := rfl
  have k4 : pp.kDelta = pp.kLast + (pp.m - 1) := rfl
  have hlen : (tableEntries pp).length = pp.kDelta := by
    simp only [tableEntries, hl, List.length_append, List.length_map, List.length_range]
    omega
  obtain ⟨σ', e, c⟩ := tables_copied C env ω natP hs (permHead natP pp ++ V0) σ
  have hf : ∀ k, ¬ stackPW pp.kDelta k → σ' k = σ k := fun k hk =>
    c.2 k fun j hj h => hk ⟨j, by omega, by simpa using h⟩
  have word : ∀ {e : CopyEntry} {s : CommitSlot} {rot : Int} {v : Fr r},
      e = some (.at (p.evalAt s rot)) → (s, rot) ∈ p.protocol.evals →
      v = rd.evalNamed p.protocol s rot → entryW (natP).dataBase σ e = wd v := by
    rintro _ s rot _ rfl hm rfl
    exact evalAt_read hi hm
  refine ⟨_, σ', e, rfl, ⟨fun j hj => ?_, fun j hj => ?_, fun s hs' => ?_, fun s hs' => ?_,
    fun s hs' => ?_⟩, ⟨⟨?_, fun s hs' => ?_⟩, fun i h1 h2 => ?_⟩, hf⟩
  · have := c.part [] (fs := pp.vals) _ rfl (k := 0) rfl hj
    rw [Nat.zero_add] at this
    rw [this]
    have hj' : j < vk.cs.permutation.columns.toList.length := by simpa [hn, h3] using hj
    have h6 := (List.forall₂_iff_get.1 (mapM_ok h1)).2 j hj' (hvs ▸ hj)
    subst hvs
    refine (column_word hi h6).trans ?_
    have h7 := columnEval_eq (P := p.protocol) (rd := rd) (lg := lg) S.queried
      (List.get_mem vk.cs.permutation.columns.toList ⟨j, hj'⟩)
    have h8 : (permA).vals.getD j 0 = okD 0 (Permutation.columnEval vk.cs
        (vk.cs.permutation.columns.toList.get ⟨j, hj'⟩) (vals).advice (vals).fixed
        (vals).inst) := by
      have : j < vk.cs.permutation.columns.size := by simpa using hj'
      simp [permArgOf, List.getD_eq_getElem?_getD, this]
    rw [h8, h7]
    rfl
  · have hj' : j < p.protocol.permColumns := hn ▸ hj
    refine (c.part pp.vals (fs := pp.sigmas.map some) _ rfl (k := pp.n) (Nat.zero_add _).symm
      (by simpa [hs] using hj)).trans (word (s := .sigma j) (rot := 0) ?_ (sigma_mem hj') ?_)
    · simp [hss, Plan.sigmaPtrs]
    · simp [permArgOf, idInOf, List.getD_eq_getElem?_getD, hj']
  · have hs2 : s < p.protocol.permSets := hm ▸ hs'
    refine (c.part (pp.vals ++ pp.sigmas.map some) (fs := pp.zs.map fun z => some z.1) _
      (List.append_assoc ..) (k := pp.kCur) ?_ (by simpa [PermPlan.m] using hs')).trans
      (word (s := .permProduct 0 s) (rot := 0) ?_ (perm_mem.2 ⟨hs2, .inl rfl⟩) ?_)
    · simp only [List.length_append, List.length_map]; omega
    · simp [hzs, Plan.productPtrs]
    · rw [permArg_z hs2]
  · have hs2 : s < p.protocol.permSets := hm ▸ hs'
    refine (c.part (pp.vals ++ pp.sigmas.map some ++ pp.zs.map fun z => some z.1)
      (fs := pp.zs.map fun z => some z.2.1) _ (by simp only [List.append_assoc]; rfl)
      (k := pp.kNext) ?_ (by simpa [PermPlan.m] using hs')).trans
      (word (s := .permProduct 0 s) (rot := 1) ?_ (perm_mem.2 ⟨hs2, .inr (.inl rfl)⟩) ?_)
    · simp only [List.length_append, List.length_map]; omega
    · simp [hzs, Plan.productPtrs]
    · rw [permArg_z hs2]
  · have hs2 : s + 1 < p.protocol.permSets := by omega
    refine (c.part (pp.vals ++ pp.sigmas.map some ++ (pp.zs.map fun z => some z.1) ++
      pp.zs.map fun z => some z.2.1) (fs := pp.zs.filterMap fun z => z.2.2.map some) []
      (by simp only [List.append_assoc, List.append_nil]; rfl)
      (k := pp.kLast) ?_ ?_).trans
      (word (s := .permProduct 0 s) (rot := -(p.protocol.rotationLast : Int)) ?_
        (perm_mem.2 ⟨by omega, .inr (.inr ⟨hs2, rfl⟩)⟩) ?_)
    · simp only [List.length_append, List.length_map]; omega
    · rw [hl]; simpa [hm] using hs'
    · simp [hl]
    · rw [permArg_z (by omega)]; simp [hs2]
  · rw [hf _ (by simp [stackPW])]; exact ha.main
  · rw [hf _ (by simp [stackPW])]; exact ha.bucket s hs'
  · rw [hf _ (by simp [stackPW])]; exact ha.pow i h1 h2

end Tables

end Midfall.Proofs.Algebra.Stages
