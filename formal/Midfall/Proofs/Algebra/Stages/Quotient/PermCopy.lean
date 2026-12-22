import Midfall.Proofs.Algebra.Stages.QuotientFamilies

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.PermCopy: tables filled from memory

## Purpose
The body of the permutation argument first copies the evaluations it reads into five tables at the
start of the scratch memory, so that its products can be loops (`permTablesPC`). This file proves
what the copying does, for any list of entries; `PermTables.lean` applies it to the five tables.
Layer: algebra (SPEC §10).

## Main definitions
* `entryW`: the word that an entry of a table stands for.
* `Copied`: what a copy leaves: the words of the entries, and nothing else changed.
* `tableEntries`: the entries of the five tables in a row.

## Main statements
* `copyRuns_sem`: **a table filled from memory holds the words of its entries**, for every list.
* `tables_copied`: the five tables are one copy.

## Proof strategy
`copyRunsPC` prints a loop for three or more sources at equal distances and one store for any other
entry. Both are a `Copied`, and two copies in a row are one (`Copied.append`), so the proof for a
list is an induction in which only the loop needs an invariant. The invariant says nothing about the
counter, because the meaning reads slots and not addresses. The sources are in `data` and the
targets in `stack`, so no copy changes a source.

## Assumptions
None.

## Not covered
That the addresses printed for the tables are the addresses of these slots: this is the coverage
layer. That the scratch has room for the tables: `QuotFacts`.

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust: `lowering/quotient.rs:1057-1140`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientBlock ProtocolPlan)
open Midfall.Gen.Quotient hiding frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### A table copied from memory -/

/-- **The word of an entry**: the source word, or 1 for the literal that stands for a simple
    selector. `d` is the address of the data region's first word. -/
def entryW (d : Nat) (σ : Store) : CopyEntry → U256
  | some w => σ (.mem "data" (dataIx d w.addr))
  | none => 1

/-- The printed value of an entry is its word. Used by `copyRuns_sem`. -/
theorem entry_eval (env : ExecEnv) (d : Nat) (e : CopyEntry) (V : Vars) (σ : Store) :
    (e.valPE d).toAExpr.eval env V σ = entryW d σ e := by
  cases e <;> rfl

/-- **What a copy leaves**: from the store `σ`, entry `j` of `es` is in word `k0 + j` of the stack
    region of `σ'`, and every other slot is as in `σ`. -/
def Copied (d k0 : Nat) (es : List CopyEntry) (σ σ' : Store) : Prop :=
  (∀ j (h : j < es.length), σ' (.mem "stack" (k0 + j)) = entryW d σ es[j]) ∧
    ∀ x, (∀ j < es.length, x ≠ .mem "stack" (k0 + j)) → σ' x = σ x

/-- A copy changes no source. Used by `Copied.append`. -/
theorem Copied.data {d k0 : Nat} {es : List CopyEntry} {σ σ' : Store} (h : Copied d k0 es σ σ')
    (e : CopyEntry) : entryW d σ' e = entryW d σ e := by
  cases e with
  | none => rfl
  | some w => exact h.2 _ fun _ _ => by simp

/-- **Two copies in a row are one copy**, when the second table starts where the first one ends.
    Used by `copyRun_sem`, `copyRuns_sem` and `tables_copied`. -/
theorem Copied.append {d k0 k1 : Nat} {es fs : List CopyEntry} {σ σ₁ σ₂ : Store}
    (h : Copied d k0 es σ σ₁) (hk : k1 = k0 + es.length) (h' : Copied d k1 fs σ₁ σ₂) :
    Copied d k0 (es ++ fs) σ σ₂ := by
  subst hk
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · by_cases hl : j < es.length
    · rw [h'.2 _ fun i hi => by simp; omega, h.1 j hl, List.getElem_append_left hl]
    · have h2 := h'.1 (j - es.length) (by simp at hj; omega)
      rw [show k0 + es.length + (j - es.length) = k0 + j by omega] at h2
      rw [h2, h.data, List.getElem_append_right (by omega)]
  · have h3 : ∀ i < fs.length, x ≠ .mem "stack" (k0 + es.length + i) := fun i hi => by
      have := hx (es.length + i) (by simp; omega)
      rwa [← Nat.add_assoc] at this
    rw [h'.2 x h3, h.2 x fun i hi => hx i (by simp; omega)]

/-- **One part of a copied table.** When `fs` stands after `es` in the list of all entries, the word
    of its entry `j` is `j` words after the start `k` of `fs`. Used by `permTables_sem`, once for
    each of the five tables. -/
theorem Copied.part {d k0 : Nat} (es : List CopyEntry) {fs all : List CopyEntry}
    (gs : List CopyEntry) {σ σ' : Store} (h : Copied d k0 all σ σ') (he : es ++ (fs ++ gs) = all)
    {k : Nat} (hk : k = k0 + es.length) {j : Nat} (hj : j < fs.length) :
    σ' (.mem "stack" (k + j)) = entryW d σ fs[j] := by
  subst he hk
  have h1 := h.1 (es.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  rw [h1, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

/-- **The entries of a run**: `runLength` counts entries that exist, and these are the addresses
    `src`, `src + stride`, and so on. Used by `copyRuns_sem`. -/
theorem run_entries (stride : Nat) : ∀ (es : List CopyEntry) (src : Nat),
    runLength stride src es ≤ es.length ∧ es.take (runLength stride src es) =
      (List.range (runLength stride src es)).map fun j => some (.at (src + j * stride))
  | [], src => ⟨le_rfl, rfl⟩
  | e :: es, src => by
    unfold runLength
    split
    next h =>
      obtain ⟨h1, h2⟩ := run_entries stride es (src + stride)
      have he : e = some (.at src) := by
        unfold CopyEntry.addr? at h
        split at h <;> cases h
        rfl
      refine ⟨by simp; omega, ?_⟩
      rw [Nat.add_comm 1, List.take_succ_cons, h2, List.range_succ_eq_map, List.map_cons, he,
        List.map_map]
      simp [Function.comp_def, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    next h => simp

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **The loop of a run** copies `n` words that stand `stride` bytes apart, and leaves the variables
    as they were. In words: from every state it ends normally, and it is a copy of the entries
    `src + j·stride`. Used by `copyRuns_sem`.

    Invariant: before iteration `j` the first `j` words are copied. Its counter has some value,
    which is not needed. -/
theorem copyRun_sem (d : Nat) (dst : String) (k0 k : Nat) (pfx : String) (src stride n : Nat)
    (V : Vars) (σ : Store) :
    ∃ σ', (copyRunPC d dst k0 k pfx src stride n).toACode.sem C env ω V σ = .next V σ' ∧
      Copied d (k0 + k) ((List.range n).map fun j => some (.at (src + j * stride))) σ σ' := by
  let i := pfx ++ "_i"
  let body : Nat → List ACode := fun j => toACodeL
    [.letE (pfx ++ "_dst_off") (.op2 .shl (pd 5) (pv i)),
     .letE (pfx ++ "_src_off") (if stride = 0x20 then pv (pfx ++ "_dst_off") else
       .op2 .mul (pv i) (pm stride)),
     .store (padd (padd (pv dst) (pm (32 * k))) (pv (pfx ++ "_dst_off"))) "stack" (k0 + k + j)
       (.load (padd (pm src) (pv (pfx ++ "_src_off"))) "data" (dataIx d (src + j * stride)))]
  obtain ⟨V', σ', h1, ⟨w, h2⟩, h3⟩ := forIter_inv (iterStep
      (fun i W τ => blockRes W (semL C env ω (body i) W τ))
      (fun _ W τ => blockRes W (semL C env ω (toACodeL [.assign i (padd (pv i) (pd 1))]) W τ)))
    (fun j V' σ' => (∃ w, V' = (i, w) :: V) ∧
      Copied d (k0 + k) ((List.range j).map fun j => some (.at (src + j * stride))) σ σ') n 0
    (fun j _ _ V' σ' h => by
      obtain ⟨⟨w, rfl⟩, h⟩ := h
      refine ⟨(i, w + 1) :: V, σ'.set (.mem "stack" (k0 + k + j))
        (σ' (.mem "data" (dataIx d (src + j * stride)))), ?_, ⟨_, rfl⟩, ?_⟩
      · simp [iterStep, body, toACodeL, PCode.toACode, semL, ACode.sem, blockRes, restoreV,
          PExpr.toAExpr, AExpr.eval, pv, pm, vset, look_cons, Op2.eval]
      · rw [List.range_succ, List.map_append]
        refine h.append (k1 := k0 + k + j) (by simp) ⟨fun m hm => ?_, fun x hx => ?_⟩
        · obtain rfl : m = 0 := by simpa using hm
          simp [Store.set, entryW, EvalWord.addr]
        · have := hx 0 (by simp)
          simp at this
          simp [Store.set, this])
    ((i, 0) :: V) σ ⟨⟨0, rfl⟩, by simp, fun _ _ => rfl⟩
  rw [Nat.zero_add] at h3
  refine ⟨σ', ?_, h3⟩
  subst h2
  have hi : semL C env ω (toACodeL [.letE i (pd 0)]) V σ = .next ((i, 0) :: V) σ := rfl
  have hl : ACode.sem C env ω (cloopPC n i (pd n) fun j =>
      [.letE (pfx ++ "_dst_off") (.op2 .shl (pd 5) (pv i)),
       .letE (pfx ++ "_src_off") (if stride = 0x20 then pv (pfx ++ "_dst_off") else
         .op2 .mul (pv i) (pm stride)),
       .store (padd (padd (pv dst) (pm (32 * k))) (pv (pfx ++ "_dst_off"))) "stack" (k0 + k + j)
         (.load (padd (pm src) (pv (pfx ++ "_src_off"))) "data"
           (dataIx d (src + j * stride)))]).toACode V σ = .next V σ' := by
    rw [cloopPC, PCode.toACode, ACode.sem, hi]
    dsimp only
    rw [h1]
    simp [blockRes, restoreV]
  change blockRes V (semL C env ω [_] V σ) = _
  rw [semL_single, hl]
  simp [blockRes, restoreV]

/-- **A table filled from memory.** In words: for every list of entries, the lines of `copyRunsPC`
    end normally with the same variables, and what they leave is a copy of the list, whichever
    entries are copied by a loop. `h`: the bound of the recursion is large enough. Used by
    `tables_copied`. -/
theorem copyRuns_sem (d : Nat) (dst : String) (k0 : Nat) (pfx : String) :
    ∀ (fuel k : Nat) (es : List CopyEntry) (V : Vars) (σ : Store), es.length ≤ fuel →
      ∃ σ', semL C env ω (toACodeL (copyRunsPC d dst k0 pfx fuel k es)) V σ = .next V σ' ∧
        Copied d (k0 + k) es σ σ'
  | fuel, k, [], V, σ, _ => by
    refine ⟨σ, ?_, by simp, fun _ _ => rfl⟩
    cases fuel <;> rfl
  | 0, k, e :: es, V, σ, h => by simp at h
  | fuel + 1, k, e :: es, V, σ, h => by
    have h' : es.length ≤ fuel := by simpa using h
    have one : ∃ σ', semL C env ω (toACodeL
        (PCode.store (padd (pv dst) (pm (32 * k))) "stack" (k0 + k) (e.valPE d) ::
          copyRunsPC d dst k0 pfx fuel (k + 1) es)) V σ = .next V σ' ∧
        Copied d (k0 + k) (e :: es) σ σ' := by
      obtain ⟨σ', h1, h2⟩ := copyRuns_sem d dst k0 pfx fuel (k + 1) es V
        (σ.set (.mem "stack" (k0 + k)) (entryW d σ e)) h'
      refine ⟨σ', ?_, ?_⟩
      · rw [toACodeL, semL_cons_next (V' := V) (σ' := σ.set (.mem "stack" (k0 + k)) (entryW d σ e))
          _ (by rw [PCode.toACode, ACode.sem, entry_eval]), h1]
      · refine Copied.append (es := [e]) (k1 := k0 + (k + 1)) ⟨fun j hj => ?_, fun x hx => ?_⟩
          (by simp; omega) h2
        · obtain rfl : j = 0 := by simpa using hj
          simp [Store.set]
        · have := hx 0 (by simp)
          simp at this
          simp [Store.set, this]
    unfold copyRunsPC
    dsimp only
    split
    next a b h1 h2 =>
      generalize hN : (if a < b then runLength (b - a) a (e :: es) else 1) = n
      by_cases hn : n < 3
      · rw [ite_eq_left hn]; exact one
      · rw [ite_eq_right hn]
        have hab : a < b := by by_contra hc; rw [ite_eq_right hc] at hN; omega
        rw [ite_eq_left hab] at hN
        obtain ⟨r1, r2⟩ := run_entries (b - a) (e :: es) a
        rw [hN] at r1 r2
        obtain ⟨σ₁, e1, c1⟩ := copyRun_sem C env ω d dst k0 k pfx a (b - a) n V σ
        obtain ⟨σ₂, e2, c2⟩ := copyRuns_sem d dst k0 pfx fuel (k + n) (es.drop (n - 1)) V σ₁
          (by simp; omega)
        refine ⟨σ₂, by rw [toACodeL, semL_cons_next _ e1, e2], ?_⟩
        have := c1.append (by simp; omega) c2
        rwa [← r2, show es.drop (n - 1) = (e :: es).drop n by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp, List.take_append_drop] at this
    · exact one

/-- **The entries of the five tables**, one after the other: the columns, their permutation
    evaluations, the products at `x`, at `ωx`, and at `ω^last x` where the plan has one. -/
def tableEntries (pp : PermPlan) : List CopyEntry :=
  pp.vals ++ (pp.sigmas.map some ++ ((pp.zs.map fun z => some z.1) ++
    ((pp.zs.map fun z => some z.2.1) ++ pp.zs.filterMap fun z => z.2.2.map some)))

/-- **The five tables are one copy**, from word 0 of the stack region. `hs`: there is one
    permutation evaluation for each column; the plan places the third table after `2n` words. Used
    by `permTables_sem`. -/
theorem tables_copied (P : NativePlan) {pp : PermPlan} (hs : pp.sigmas.length = pp.n) (V : Vars)
    (σ : Store) : ∃ σ', semL C env ω (toACodeL (permTablesPC P pp)) V σ = .next V σ' ∧
      Copied P.dataBase 0 (tableEntries pp) σ σ' := by
  obtain ⟨σ₁, e₁, c₁⟩ := copyRuns_sem C env ω P.dataBase "q_perm_vals" 0 "q_perm_val_load" _ 0
    pp.vals V σ le_rfl
  obtain ⟨σ₂, e₂, c₂⟩ := copyRuns_sem C env ω P.dataBase "q_perm_sigmas" pp.n "q_perm_sigma_load"
    _ 0 (pp.sigmas.map some) V σ₁ le_rfl
  obtain ⟨σ₃, e₃, c₃⟩ := copyRuns_sem C env ω P.dataBase "q_perm_z_cur" pp.kCur "q_perm_z_cur_load"
    _ 0 (pp.zs.map fun z => some z.1) V σ₂ le_rfl
  obtain ⟨σ₄, e₄, c₄⟩ := copyRuns_sem C env ω P.dataBase "q_perm_z_next" pp.kNext
    "q_perm_z_next_load" _ 0 (pp.zs.map fun z => some z.2.1) V σ₃ le_rfl
  obtain ⟨σ₅, e₅, c₅⟩ := copyRuns_sem C env ω P.dataBase "q_perm_z_last" pp.kLast
    "q_perm_z_last_load" _ 0 (pp.zs.filterMap fun z => z.2.2.map some) V σ₄ le_rfl
  refine ⟨σ₅, ?_, ?_⟩
  · simp only [permTablesPC, toACodeL_append, semL_append, e₁, e₂, e₃, e₄, e₅]
  · have h1 : pp.kCur = pp.n + pp.sigmas.length := by rw [hs, PermPlan.kCur]; omega
    have h2 : pp.n = pp.vals.length := rfl
    have h3 : pp.m = pp.zs.length := rfl
    exact c₁.append (by simp [h2]) (c₂.append (by simp [h1])
      (c₃.append (by simp [PermPlan.kNext, h3]) (c₄.append (by simp [PermPlan.kLast, h3]) c₅)))

end

end Midfall.Proofs.Algebra.Stages
