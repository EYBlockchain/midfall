import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Piop.Logup.Rows
import MidfallSecurity.Core.Key

/-!
# Assembly.LookupBridge: concrete layer-D bad sets and the chunked LogUp bad sets

## What this file is

The bridge from the concrete layer-D bad sets of `Assembly.Bad` to the chunked LogUp bad
sets used by `Assembly.AbsSound.satisfied_of_abs` and
`Assembly.Identities.lookup_sound_of_vanishes`.

* `thetaBad env C` is the union over lookups of `badTheta` on the rows
  `Midfall.Security.Assembly.lookupRows env L`, under the `WidthUniform` guard.
* `logupBetaBad env C θ polys` is the union over lookups of `badBeta` with the **single** chunk
  `fun _ : Fin L.inputExpressions.size => ()`.
* The lifted layer-D sets use the chunked rows
  `Midfall.Security.Logup.lookupRows C ch.user inst w (cl l)` and the chunks
  `Midfall.Security.Logup.LookupChunks.chunkOf (cl l)`.

## Directions (which side is the superset)

Under the standard environment facts (`KeyOf`, `env` interpolating `C.tables`, `env.ω = C.ω`,
and the chunking `hcl` succeeding):

* `thetaBad_subset_badTheta_chunked`:
  `thetaBad env C ⊆ ⋃ l, badTheta C.usable (chunkedRows l)`.
  The reverse inclusion is `badTheta_chunked_subset_thetaBad` under the `WidthUniform` guard on
  the concrete rows (when the guard fails `thetaBad` is empty).  The row data (selector, input
  tuple, table tuple) agree under the equivalence `chunkInputEquiv` given by
  `chunkByDegree_flatten`.
* `badBeta_chunked_subset_logupBetaBad`:
  `⋃ l, badBeta C.usable C.n (chunkOf (cl l)) (chunkedRows l) θ m_chunked ⊆ logupBetaBad env C θ polys`
  (with `m_chunked l i = (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i)`).  The **single-chunk
  concrete bad set is the superset** of the chunked union.  A chunked `RowIdentities` gives a
  single-chunk `RowIdentities` with helper `h' _ i := ∑ c, h c i` and the same accumulator `Z`;
  the helper identity is the algebraic partition identity `chunked_helper_merge` below (valid at
  poles too, since it is multiplied out).  Thus a challenge outside the concrete `logupBetaBad`
  is outside every chunked `badBeta`, which is the direction the T3 assembly needs.

The converse inclusion `logupBetaBad ⊆ ⋃ l, badBeta (chunkOf ...)` is **false** in general: a
single chunk admits any configuration with at least two zero factors (the multiplied-out helper
equation is `0 = 0`), whereas a split into two chunks can have a simple pole in each chunk, where
`helper_at_simple_pole` forbids any helper value (explicit toy counterexample:
`not_logupBetaBad_subset_badBeta_chunked_at`).  We therefore prove the true, usable direction
`badBeta_chunked_subset_logupBetaBad`.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Logup Midfall.Security.Vanishing Midfall.Security.Abstract

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## 1. Chunking facts and row agreement -/

/-- A successful chunking preserves the lookup's selector. -/
theorem chunk_selector {F : Type} {L : LogupBatchedArgument F} {deg : ℕ}
    {cl : LogupChunkedArgument F} (h : L.chunkByDegree deg = .ok cl) :
    cl.selector = L.selector := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, -, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, -, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  rfl

/-- A successful chunking preserves the lookup's table expressions. -/
theorem chunk_table {F : Type} {L : LogupBatchedArgument F} {deg : ℕ}
    {cl : LogupChunkedArgument F} (h : L.chunkByDegree deg = .ok cl) :
    cl.tableExpressions = L.tableExpressions := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, -, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, -, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  rfl

/-- The flattened input tuples of a successful chunking are the lookup's input expressions. -/
theorem chunk_inputTuples {q : ℕ} [Fact (Nat.Prime q)]
    {L : LogupBatchedArgument (Fr q)} {deg : ℕ}
    {cl : LogupChunkedArgument (Fr q)} (h : L.chunkByDegree deg = .ok cl) :
    LookupChunks.lookupInputTuples cl = L.inputExpressions.toList :=
  chunkByDegree_flatten h

/-- The number of input positions of a chunked lookup is the lookup's input count. -/
theorem chunk_numInputTuples {q : ℕ} [Fact (Nat.Prime q)]
    {L : LogupBatchedArgument (Fr q)} {deg : ℕ}
    {cl : LogupChunkedArgument (Fr q)} (h : L.chunkByDegree deg = .ok cl) :
    LookupChunks.numInputTuples cl = L.inputExpressions.size := by
  unfold LookupChunks.numInputTuples
  rw [chunk_inputTuples h, Array.length_toList]

/-- The equivalence between the chunked input positions and the batched input positions. -/
def chunkInputEquiv {q : ℕ} [Fact (Nat.Prime q)]
    (L : LogupBatchedArgument (Fr q)) (cl : LogupChunkedArgument (Fr q))
    (hflat : LookupChunks.lookupInputTuples cl = L.inputExpressions.toList) :
    Fin (LookupChunks.numInputTuples cl) ≃ Fin L.inputExpressions.size := by
  have h : LookupChunks.numInputTuples cl = L.inputExpressions.size := by
    unfold LookupChunks.numInputTuples
    rw [hflat, Array.length_toList]
  exact
    { toFun := fun j => ⟨j.val, h ▸ j.isLt⟩
      invFun := fun j => ⟨j.val, h.symm ▸ j.isLt⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun j => Fin.ext rfl }

/-- The row value of an expression in `env` is Core's `denote` on a domain row. -/
theorem rowVal_eq_denote {C : Circuit (Fr p)} (env : PolyEnv (Fr p))
    (chal inst : Array (Fr p)) (w : Assignment (Fr p))
    (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables chal inst w) C.n)
    (i : ℕ) (hi : i < C.n) (e : Expression (Fr p)) :
    rowVal env e i = C.denote chal inst w i e := by
  unfold rowVal
  have hn : 0 < C.n := by simpa [Circuit.n] using Nat.two_pow_pos C.k
  rw [eval_denotePoly_pow env (C.tables chal inst w) hω hn hI i hi e,
    tables_eval_eq_denote]

/-- The primitive-root hypothesis from a key and `env.ω = C.ω`. -/
theorem primitive_of_key {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    {env : PolyEnv (Fr p)} (hωenv : env.ω = C.ω) :
    IsPrimitiveRoot env.ω C.n := by
  rw [hωenv]
  simpa [Circuit.n] using hK.domain.primitive

/-- Selector rows of the concrete and chunked readings agree on domain rows. -/
theorem lookupRows_sel_eq {q : ℕ} [Fact (Nat.Prime q)]
    {C : Circuit (Fr q)} (env : PolyEnv (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (L : LogupBatchedArgument (Fr q))
    (cl : LogupChunkedArgument (Fr q)) {deg : ℕ}
    (hcl : L.chunkByDegree deg = .ok cl)
    (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables chal inst w) C.n)
    (i : ℕ) (hi : i < C.n) :
    (Logup.lookupRows C chal inst w cl).sel i =
      (Midfall.Security.Assembly.lookupRows env L).sel i := by
  simp only [Logup.lookupRows_sel, Midfall.Security.Assembly.lookupRows, rowVal]
  rw [chunk_selector hcl]
  exact (rowVal_eq_denote (C := C) env chal inst w hω hI i hi L.selector).symm

/-- Input rows of the concrete and chunked readings agree under `chunkInputEquiv`. -/
theorem lookupRows_input_eq {q : ℕ} [Fact (Nat.Prime q)]
    {C : Circuit (Fr q)} (env : PolyEnv (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (L : LogupBatchedArgument (Fr q))
    (cl : LogupChunkedArgument (Fr q)) {deg : ℕ}
    (hcl : L.chunkByDegree deg = .ok cl)
    (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables chal inst w) C.n)
    (i : ℕ) (hi : i < C.n) (j : Fin (LookupChunks.numInputTuples cl)) :
    (Logup.lookupRows C chal inst w cl).input i j =
      (Midfall.Security.Assembly.lookupRows env L).input i
        (chunkInputEquiv L cl (chunk_inputTuples hcl) j) := by
  classical
  let e := chunkInputEquiv L cl (chunk_inputTuples hcl)
  simp only [Logup.lookupRows_input, Midfall.Security.Assembly.lookupRows, rowVal,
    chunkInputEquiv, Equiv.coe_fn_mk]
  have hflat := chunk_inputTuples hcl
  have harray : (LookupChunks.lookupInputTuples cl).get ⟨j.val, j.isLt⟩ =
      L.inputExpressions[(e j).val]'(e j).isLt := by
    simp only [List.get_eq_getElem, hflat, Array.getElem_toList]
    rfl
  change ((LookupChunks.lookupInputTuples cl).get ⟨j.val, j.isLt⟩).toList.map
      (fun ex => C.denote chal inst w i ex) =
    (L.inputExpressions[(e j).val]'(e j).isLt).toList.map
      (fun ex => (denotePoly env ex).eval (env.ω ^ i))
  rw [harray]
  apply List.map_congr_left
  intro ex _
  exact (rowVal_eq_denote (C := C) env chal inst w hω hI i hi ex).symm

/-- Table rows of the concrete and chunked readings agree on domain rows. -/
theorem lookupRows_table_eq {q : ℕ} [Fact (Nat.Prime q)]
    {C : Circuit (Fr q)} (env : PolyEnv (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (L : LogupBatchedArgument (Fr q))
    (cl : LogupChunkedArgument (Fr q)) {deg : ℕ}
    (hcl : L.chunkByDegree deg = .ok cl)
    (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables chal inst w) C.n)
    (i : ℕ) (hi : i < C.n) :
    (Logup.lookupRows C chal inst w cl).table i =
      (Midfall.Security.Assembly.lookupRows env L).table i := by
  simp only [Logup.lookupRows_table, Midfall.Security.Assembly.lookupRows, rowVal, chunk_table hcl]
  apply List.map_congr_left
  intro ex _
  exact (rowVal_eq_denote (C := C) env chal inst w hω hI i hi ex).symm

/-! ## 2. Row congruence for `badTheta` -/

/-- Rows on a domain (`i < n`) with matching selector, input (under an equivalence of input
    indices) and table data have the same `badTheta` set. -/
theorem badTheta_congr_rows {q : ℕ} [Fact (Nat.Prime q)]
    {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (R₁ : Rows (Fr q) ι₁) (R₂ : Rows (Fr q) ι₂) (e : ι₁ ≃ ι₂)
    {u n : ℕ} (hun : u ≤ n)
    (hsel : ∀ i < n, R₁.sel i = R₂.sel i)
    (hinput : ∀ i < n, ∀ j, R₁.input i j = R₂.input i (e j))
    (htable : ∀ i < n, R₁.table i = R₂.table i) :
    badTheta u R₁ = badTheta u R₂ := by
  classical
  have hLook : LookupSatisfied u R₁ ↔ LookupSatisfied u R₂ := by
    constructor
    · intro h i hi hsi2 j
      have hsi1 : R₁.sel i = 1 := by rw [hsel i (hi.trans_le hun)]; exact hsi2
      obtain ⟨i', hi', heq⟩ := h i hi hsi1 (e.symm j)
      refine ⟨i', hi', ?_⟩
      have h1 : R₁.input i (e.symm j) = R₂.input i j := by
        simpa using hinput i (hi.trans_le hun) (e.symm j)
      rw [← h1, heq]
      exact htable i' (hi'.trans_le hun)
    · intro h i hi hsi1 j
      have hsi2 : R₂.sel i = 1 := by rw [← hsel i (hi.trans_le hun)]; exact hsi1
      obtain ⟨i', hi', heq⟩ := h i hi hsi2 (e j)
      refine ⟨i', hi', ?_⟩
      have h1 := hinput i (hi.trans_le hun) j
      rw [h1, heq]
      exact (htable i' (hi'.trans_le hun)).symm
  have hCompR : ∀ θ : Fr q, CompressedSatisfied u R₁ θ → CompressedSatisfied u R₂ θ := by
    intro θ h i hi hsi2 j
    have hsi1 : R₁.sel i = 1 := by rw [hsel i (hi.trans_le hun)]; exact hsi2
    obtain ⟨i', hi', heq⟩ := h i hi hsi1 (e.symm j)
    dsimp only at heq
    refine ⟨i', hi', ?_⟩
    change compress θ (R₂.input i j) = compress θ (R₂.table i')
    have h1 : compress θ (R₁.input i (e.symm j)) = compress θ (R₂.input i j) := by
      simpa using congrArg (compress θ) (hinput i (hi.trans_le hun) (e.symm j))
    have ht : compress θ (R₁.table i') = compress θ (R₂.table i') :=
      congrArg (compress θ) (htable i' (hi'.trans_le hun))
    rw [← h1, heq, ht]
  have hCompL : ∀ θ : Fr q, CompressedSatisfied u R₂ θ → CompressedSatisfied u R₁ θ := by
    intro θ h i hi hsi1 j
    have hsi2 : R₂.sel i = 1 := by rw [← hsel i (hi.trans_le hun)]; exact hsi1
    obtain ⟨i', hi', heq⟩ := h i hi hsi2 (e j)
    dsimp only at heq
    refine ⟨i', hi', ?_⟩
    change compress θ (R₁.input i j) = compress θ (R₁.table i')
    have h1 := congrArg (compress θ) (hinput i (hi.trans_le hun) j)
    have ht := congrArg (compress θ) (htable i' (hi'.trans_le hun))
    rw [h1, heq]
    exact ht.symm
  ext θ
  constructor
  · rintro ⟨hnl, hc⟩
    exact ⟨fun hs => hnl (hLook.mpr hs), hCompR θ hc⟩
  · rintro ⟨hnl, hc⟩
    exact ⟨fun hs => hnl (hLook.mp hs), hCompL θ hc⟩

/-- Row agreement for a chunked lookup gives equality of the concrete and chunked `badTheta`. -/
theorem badTheta_concrete_eq_chunked {q : ℕ} [Fact (Nat.Prime q)]
    {C : Circuit (Fr q)} (env : PolyEnv (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (L : LogupBatchedArgument (Fr q))
    (cl : LogupChunkedArgument (Fr q)) {deg : ℕ}
    (hcl : L.chunkByDegree deg = .ok cl)
    (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables chal inst w) C.n) :
    badTheta C.usable (Midfall.Security.Assembly.lookupRows env L) =
      badTheta C.usable (Logup.lookupRows C chal inst w cl) := by
  have hun : C.usable ≤ C.n := le_of_lt (usable_lt_n C)
  let e := chunkInputEquiv L cl (chunk_inputTuples hcl)
  refine (badTheta_congr_rows
    (Midfall.Security.Assembly.lookupRows env L)
    (Logup.lookupRows C chal inst w cl)
    (e.symm) hun ?_ ?_ ?_)
  · intro i hi
    exact (lookupRows_sel_eq env chal inst w L cl hcl hω hI i hi).symm
  · intro i hi j
    -- `e.symm j` is a chunked input index; read its row in the concrete rows
    have h := lookupRows_input_eq env chal inst w L cl hcl hω hI i hi (e.symm j)
    have hsymm : e (e.symm j) = j := Equiv.apply_symm_apply e j
    rw [hsymm] at h
    exact h.symm
  · intro i hi
    exact (lookupRows_table_eq env chal inst w L cl hcl hω hI i hi).symm

/-- Width uniformity transports between the concrete and chunked rows. -/
theorem widthUniform_concrete_iff_chunked {q : ℕ} [Fact (Nat.Prime q)]
    {C : Circuit (Fr q)} (env : PolyEnv (Fr q)) (chal inst : Array (Fr q))
    (w : Assignment (Fr q)) (L : LogupBatchedArgument (Fr q))
    (cl : LogupChunkedArgument (Fr q)) {deg wdt : ℕ}
    (hcl : L.chunkByDegree deg = .ok cl)
    (hω : IsPrimitiveRoot env.ω C.n)
    (hI : Interpolates env (C.tables chal inst w) C.n) :
    WidthUniform C.usable wdt (Midfall.Security.Assembly.lookupRows env L) ↔
      WidthUniform C.usable wdt (Logup.lookupRows C chal inst w cl) := by
  have hun : C.usable ≤ C.n := le_of_lt (usable_lt_n C)
  let e := chunkInputEquiv L cl (chunk_inputTuples hcl)
  constructor
  · rintro ⟨hin, ht⟩
    refine ⟨fun i hi j => ?_, fun i hi => ?_⟩
    · have h := hin i hi (e j)
      rw [lookupRows_input_eq env chal inst w L cl hcl hω hI i (hi.trans_le hun) j]
      exact h
    · rw [lookupRows_table_eq env chal inst w L cl hcl hω hI i (hi.trans_le hun)]
      exact ht i hi
  · rintro ⟨hin, ht⟩
    refine ⟨fun i hi j => ?_, fun i hi => ?_⟩
    · have h := hin i hi (e.symm j)
      have hir := lookupRows_input_eq env chal inst w L cl hcl hω hI i (hi.trans_le hun) (e.symm j)
      rw [Equiv.apply_symm_apply] at hir
      rw [← hir]
      exact h
    · rw [← lookupRows_table_eq env chal inst w L cl hcl hω hI i (hi.trans_le hun)]
      exact ht i hi

/-! ## 3. `thetaBad` ↔ chunked `badTheta` -/

/-- The syntactic form of lookup width uniformity, suitable as a possible `KeyOf` field. -/
def LookupWidthUniform (C : Circuit (Fr p)) : Prop :=
  ∀ L ∈ C.cs.lookups, ∀ ins ∈ L.inputExpressions, ins.size = L.tableExpressions.size

/-- The standalone predicate gives exactly the row-level guard used by `thetaBad`.  This is the
    adapter needed if C31 is adopted as a key condition rather than an extra T3 hypothesis. -/
theorem widthUniform_lookupRows (C : Circuit (Fr p)) (env : PolyEnv (Fr p))
    (hW : LookupWidthUniform C) (l : Fin C.cs.lookups.size) :
    WidthUniform C.usable (C.cs.lookups[l.1]'l.2).tableExpressions.size
      (Midfall.Security.Assembly.lookupRows env (C.cs.lookups[l.1]'l.2)) := by
  let L := C.cs.lookups[l.1]'l.2
  constructor
  · intro i hi j
    have h := hW L (Array.getElem_mem l.2) (L.inputExpressions[j.1]'j.2)
      (Array.getElem_mem j.2)
    simpa [Midfall.Security.Assembly.lookupRows, L] using h
  · intro i hi
    simpa [Midfall.Security.Assembly.lookupRows, L]

/-- A membership in `badTheta` of a concrete lookup with its width guard gives `thetaBad`. -/
theorem mem_thetaBad_of_width
    (C : Circuit (Fr p)) (env : PolyEnv (Fr p))
    (l : Fin C.cs.lookups.size) (θ : Fr p)
    (hw : WidthUniform C.usable (C.cs.lookups[l.1]'l.2).tableExpressions.size
      (Midfall.Security.Assembly.lookupRows env (C.cs.lookups[l.1]'l.2)))
    (hθ : θ ∈ Logup.badTheta C.usable
      (Midfall.Security.Assembly.lookupRows env (C.cs.lookups[l.1]'l.2))) :
    θ ∈ thetaBad env C := by
  unfold thetaBad
  rw [Set.mem_iUnion]
  refine ⟨l, ?_⟩
  rw [dif_pos hw]
  exact hθ

/-- **Concrete `thetaBad` is inside the chunked `badTheta` union.** -/
theorem thetaBad_subset_badTheta_chunked
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (env : PolyEnv (Fr p)) (w : Assignment (Fr p))
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (θ : Fr p) (hθ : θ ∈ thetaBad env C) :
    ∃ l : Fin C.cs.lookups.size,
      θ ∈ Logup.badTheta C.usable (Logup.lookupRows C ch.user inst w (cl l)) := by
  unfold thetaBad at hθ
  rw [Set.mem_iUnion] at hθ
  obtain ⟨l, hl⟩ := hθ
  let L := C.cs.lookups[l.1]'l.2
  have hω := primitive_of_key (P := P) hK hωenv
  by_cases hw : WidthUniform C.usable L.tableExpressions.size
      (Midfall.Security.Assembly.lookupRows env L)
  · rw [dif_pos hw] at hl
    refine ⟨l, ?_⟩
    rw [← badTheta_concrete_eq_chunked env ch.user inst w L (cl l) (hcl l) hω hI]
    exact hl
  · rw [dif_neg hw] at hl
    exact hl.elim

/-- **Reverse inclusion for `thetaBad` under the width guard.** -/
theorem badTheta_chunked_subset_thetaBad
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (env : PolyEnv (Fr p)) (w : Assignment (Fr p))
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (hW : ∀ l : Fin C.cs.lookups.size,
      WidthUniform C.usable (C.cs.lookups[l.1]'l.2).tableExpressions.size
        (Midfall.Security.Assembly.lookupRows env (C.cs.lookups[l.1]'l.2)))
    (θ : Fr p)
    (hθ : θ ∈ ⋃ l : Fin C.cs.lookups.size,
      Logup.badTheta C.usable (Logup.lookupRows C ch.user inst w (cl l))) :
    θ ∈ thetaBad env C := by
  unfold thetaBad
  rw [Set.mem_iUnion] at hθ
  obtain ⟨l, hl⟩ := hθ
  rw [Set.mem_iUnion]
  refine ⟨l, ?_⟩
  let L := C.cs.lookups[l.1]'l.2
  have hω := primitive_of_key (P := P) hK hωenv
  rw [dif_pos (hW l)]
  rw [badTheta_concrete_eq_chunked env ch.user inst w L (cl l) (hcl l) hω hI]
  exact hl

/-! ## 4. Merging a chunked helper identity into a single chunk -/

/-- **The algebraic partition identity for helpers.**  Given a finite partition `chunkOf : J → Γ`
    and helper values `h c` satisfying the multiplied-out helper equation on each fibre, the sum
    `∑ c, h c` satisfies the single-chunk helper equation on all of `J`.  Holds for arbitrary
    field values (poles included), because no division is used. -/
theorem chunked_helper_merge {J Γ K : Type*} [Fintype J] [DecidableEq J]
    [Fintype Γ] [DecidableEq Γ] [CommRing K]
    (chunkOf : J → Γ) (g : J → K) (h : Γ → K)
    (hH : ∀ c, h c * ∏ j ∈ chunkSet chunkOf c, g j
      = ∑ j ∈ chunkSet chunkOf c, ∏ k ∈ (chunkSet chunkOf c).erase j, g k) :
    (∑ c, h c) * ∏ j : J, g j
      = ∑ j : J, ∏ k ∈ (Finset.univ : Finset J).erase j, g k := by
  classical
  let P : Γ → K := fun c => ∏ j ∈ chunkSet chunkOf c, g j
  let Q : Γ → K := fun c => ∑ j ∈ chunkSet chunkOf c,
    ∏ k ∈ (chunkSet chunkOf c).erase j, g k
  have hPQ : ∀ c, h c * P c = Q c := hH
  have hdisj : ((Finset.univ : Finset Γ) : Set Γ).PairwiseDisjoint (chunkSet chunkOf) := by
    intro c _ c' _ hne
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact hne (hj.symm.trans hj')
  have hpart : (Finset.univ : Finset J) =
      (Finset.univ : Finset Γ).biUnion (chunkSet chunkOf) := by
    ext j
    simp [chunkSet]
  have hprod_chunks : ∏ c : Γ, P c = ∏ j : J, g j := by
    unfold P
    have h := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset J))
      (t := (Finset.univ : Finset Γ)) (g := chunkOf) (f := g)
      (fun j _ => Finset.mem_univ _)
    simpa [chunkSet] using h
  have herase_split : ∀ (c : Γ) (j : J), j ∈ chunkSet chunkOf c →
      (Finset.univ : Finset J).erase j =
        (chunkSet chunkOf c).erase j ∪
          ((Finset.univ : Finset Γ).erase c).biUnion (chunkSet chunkOf) := by
    intro c j hj
    have hjc : chunkOf j = c := by simpa [chunkSet] using hj
    ext k
    constructor
    · intro hk
      rw [Finset.mem_erase] at hk
      obtain ⟨hkj, _⟩ := hk
      by_cases hck : chunkOf k = c
      · refine Finset.mem_union.2 (Or.inl ?_)
        rw [Finset.mem_erase]
        exact ⟨hkj, by simpa [chunkSet] using hck⟩
      · refine Finset.mem_union.2 (Or.inr ?_)
        refine Finset.mem_biUnion.2 ⟨chunkOf k, ?_, by simp [chunkSet]⟩
        rw [Finset.mem_erase]
        exact ⟨hck, Finset.mem_univ _⟩
    · intro hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [Finset.mem_erase] at hk
        obtain ⟨hkne, _⟩ := hk
        rw [Finset.mem_erase]
        exact ⟨hkne, Finset.mem_univ _⟩
      · rw [Finset.mem_biUnion] at hk
        obtain ⟨c', hc'mem, hk'⟩ := hk
        rw [Finset.mem_erase] at hc'mem
        obtain ⟨hc'ne, _⟩ := hc'mem
        have hk'c : chunkOf k = c' := by simpa [chunkSet] using hk'
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hkj
        apply hc'ne
        rw [← hk'c, hkj, hjc]
  have hdisj_erase : ∀ (c : Γ) (j : J), j ∈ chunkSet chunkOf c →
      Disjoint ((chunkSet chunkOf c).erase j)
        (((Finset.univ : Finset Γ).erase c).biUnion (chunkSet chunkOf)) := by
    intro c j hj
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    simp only [Finset.mem_erase] at hk
    obtain ⟨_, hkU⟩ := hk
    simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hkU
    rw [Finset.mem_biUnion] at hk'
    obtain ⟨c', hc'mem, hk'c⟩ := hk'
    rw [Finset.mem_erase] at hc'mem
    obtain ⟨hc'ne, _⟩ := hc'mem
    simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk'c
    exact hc'ne (hk'c.symm.trans hkU)
  have hprod_other : ∀ c : Γ,
      ∏ k ∈ ((Finset.univ : Finset Γ).erase c).biUnion (chunkSet chunkOf), g k
        = ∏ c' ∈ (Finset.univ : Finset Γ).erase c, P c' := by
    intro c
    exact Finset.prod_biUnion (f := g) (s := (Finset.univ : Finset Γ).erase c)
      (t := chunkSet chunkOf) (fun c' _ c'' _ hne => by
        refine Finset.disjoint_left.mpr fun j hj hj' => ?_
        simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
        exact hne (hj.symm.trans hj'))
  have hsum : ∑ j : J, ∏ k ∈ (Finset.univ : Finset J).erase j, g k
      = ∑ c : Γ, h c * ∏ j : J, g j := by
    have h1 : ∀ c : Γ,
        ∑ j ∈ chunkSet chunkOf c, ∏ k ∈ (Finset.univ : Finset J).erase j, g k
          = h c * ∏ j : J, g j := by
      intro c
      have hterm : ∀ j ∈ chunkSet chunkOf c,
          ∏ k ∈ (Finset.univ : Finset J).erase j, g k
            = (∏ k ∈ (chunkSet chunkOf c).erase j, g k) *
              ∏ c' ∈ (Finset.univ : Finset Γ).erase c, P c' := by
        intro j hj
        rw [herase_split c j hj, Finset.prod_union (hdisj_erase c j hj), hprod_other c]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      change Q c * ∏ c' ∈ (Finset.univ : Finset Γ).erase c, P c'
        = h c * ∏ j : J, g j
      rw [← hPQ c, mul_assoc]
      congr 1
      rw [← hprod_chunks]
      exact Finset.mul_prod_erase (Finset.univ : Finset Γ) P (Finset.mem_univ c)
    calc
      ∑ j : J, ∏ k ∈ (Finset.univ : Finset J).erase j, g k
          = ∑ j ∈ (Finset.univ : Finset Γ).biUnion (chunkSet chunkOf),
              ∏ k ∈ (Finset.univ : Finset J).erase j, g k := by
            rw [← hpart]
      _ = ∑ c ∈ (Finset.univ : Finset Γ),
              ∑ j ∈ chunkSet chunkOf c, ∏ k ∈ (Finset.univ : Finset J).erase j, g k := by
            rw [Finset.sum_biUnion]
            intro c _ c' _ hne
            refine Finset.disjoint_left.mpr fun j hj hj' => ?_
            simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
            exact hne (hj.symm.trans hj')
      _ = ∑ c : Γ, h c * ∏ j : J, g j := by
            simpa using Finset.sum_congr rfl (fun c _ => h1 c)
  rw [hsum]
  simpa using (Finset.sum_mul (Finset.univ : Finset Γ) h (∏ j : J, g j))

/-! ## 5. Products over erased points under an equivalence -/

/-- Products over `univ.erase j` are invariant under an equivalence of index types. -/
theorem prod_erase_equiv {J L M : Type*} [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] [CommMonoid M]
    (e : J ≃ L) (j : J) (f : L → M) :
    (∏ k ∈ (Finset.univ : Finset J).erase j, f (e k)) =
      ∏ k ∈ (Finset.univ : Finset L).erase (e j), f k := by
  classical
  refine Finset.prod_bij (fun k _ => e k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨?_, trivial⟩
    intro h
    exact hk.1 (e.injective h)
  · intro a _ b _ hab
    exact e.injective hab
  · intro b hb
    simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, by simp⟩
    simp only [Finset.mem_erase, Finset.mem_univ, true_and]
    refine ⟨?_, trivial⟩
    intro h
    apply hb.1
    simpa using congrArg e h
  · intro k _
    rfl

/-! ## 6. Chunked `badBeta` inside the concrete `logupBetaBad` -/

/-- Heterogeneous `Not` helper: `¬ ValuesSatisfied` transfers across equivalent input indices. -/
theorem badBeta_chunked_subset_logupBetaBad
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (env : PolyEnv (Fr p)) (w : Assignment (Fr p))
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hωenv : env.ω = C.ω)
    (hI : Interpolates env (C.tables ch.user inst w) C.n)
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (θ β : Fr p)
    (hβ : β ∈ ⋃ l : Fin C.cs.lookups.size,
      Logup.badBeta C.usable C.n (LookupChunks.chunkOf (cl l))
        (Logup.lookupRows C ch.user inst w (cl l)) θ
        (fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i))) :
    β ∈ logupBetaBad env C θ ρ.poly := by
  classical
  let u := C.usable
  let n := C.n
  have hω := primitive_of_key (P := P) hK hωenv
  have hun : u ≤ n := le_of_lt (usable_lt_n C)
  rw [Set.mem_iUnion] at hβ
  obtain ⟨l, hβl⟩ := hβ
  let L := C.cs.lookups[l.1]'l.2
  let cl_l := cl l
  let hcl_l := hcl l
  let Rconc := Midfall.Security.Assembly.lookupRows env L
  let Rcl := Logup.lookupRows C ch.user inst w cl_l
  let e := chunkInputEquiv L cl_l (chunk_inputTuples hcl_l)
  let mconc : ℕ → Fr p := fun i => (ρ.poly (idxLookupMC C l.1)).eval (env.ω ^ i)
  let mcl : ℕ → Fr p := fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i)
  -- basic equalities on domain rows
  have hsel : ∀ i, i < n → Rcl.sel i = Rconc.sel i := fun i hi =>
    lookupRows_sel_eq env ch.user inst w L cl_l hcl_l hω hI i hi
  have hinput : ∀ i, i < n → ∀ j : Fin (LookupChunks.numInputTuples cl_l),
      compress θ (Rcl.input i j) = compress θ (Rconc.input i (e j)) := by
    intro i hi j
    exact congrArg (compress θ) (lookupRows_input_eq env ch.user inst w L cl_l hcl_l hω hI i hi j)
  have htable : ∀ i, i < n →
      compress θ (Rcl.table i) = compress θ (Rconc.table i) := by
    intro i hi
    exact congrArg (compress θ) (lookupRows_table_eq env ch.user inst w L cl_l hcl_l hω hI i hi)
  have hm : ∀ i, mconc i = mcl i := by
    intro i
    simp only [mconc, mcl, hωenv]
  -- the chunked membership unfolds to failed value relation and chunked row identities
  rw [Logup.badBeta, Logup.badBetaVals] at hβl
  obtain ⟨hnotVals_cl, h, Z, hrow⟩ := hβl
  -- single-chunk failure of the value relation
  have hnotVals_conc :
      ¬ ValuesSatisfied u Rconc.sel
        (fun i j => compress θ (Rconc.input i j))
        (fun i => compress θ (Rconc.table i)) := by
    intro hsat
    apply hnotVals_cl
    intro i hi hsi j
    have hsiC : Rconc.sel i = 1 := by rw [← hsel i (hi.trans_le hun)]; exact hsi
    obtain ⟨i', hi', heq⟩ := hsat i hi hsiC (e j)
    dsimp only at heq
    refine ⟨i', hi', ?_⟩
    change compress θ (Rcl.input i j) = compress θ (Rcl.table i')
    have h1 := hinput i (hi.trans_le hun) j
    have ht := htable i' (hi'.trans_le hun)
    rw [h1, heq, ← ht]
  -- the merged helper
  let h' : Unit → ℕ → Fr p := fun _ i => ∑ c : Fin (LookupChunks.numLookupChunks cl_l), h c i
  have hhelper : ∀ c : Unit, ∀ i < n,
      h' c i * ∏ j : Fin L.inputExpressions.size,
          (compress θ (Rconc.input i j) + β)
        = ∑ j : Fin L.inputExpressions.size,
            ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase j,
              (compress θ (Rconc.input i k) + β) := by
    intro _ i hi
    let g : Fin (LookupChunks.numInputTuples cl_l) → Fr p :=
      fun j => compress θ (Rcl.input i j) + β
    have hH : ∀ c, h c i * ∏ j ∈ chunkSet (LookupChunks.chunkOf cl_l) c, g j
        = ∑ j ∈ chunkSet (LookupChunks.chunkOf cl_l) c,
            ∏ k ∈ (chunkSet (LookupChunks.chunkOf cl_l) c).erase j, g k :=
      fun c => hrow.helper c i hi
    have hmerge := chunked_helper_merge (LookupChunks.chunkOf cl_l) g (fun c => h c i) hH
    -- rewrite the merged product and sum along `e`
    have hprod :
        (∏ j : Fin (LookupChunks.numInputTuples cl_l), g j)
          = ∏ j : Fin L.inputExpressions.size,
              (compress θ (Rconc.input i j) + β) := by
      have hg : ∀ j : Fin (LookupChunks.numInputTuples cl_l),
          g j = compress θ (Rconc.input i (e j)) + β := by
        intro j
        simp only [g]
        rw [hinput i hi j]
      calc
        ∏ j : Fin (LookupChunks.numInputTuples cl_l), g j
            = ∏ j : Fin (LookupChunks.numInputTuples cl_l),
                (compress θ (Rconc.input i (e j)) + β) :=
              Finset.prod_congr rfl fun j _ => hg j
        _ = ∏ j : Fin L.inputExpressions.size,
                (compress θ (Rconc.input i j) + β) :=
              Equiv.prod_comp e (fun j => compress θ (Rconc.input i j) + β)
    have hsum :
        (∑ j : Fin (LookupChunks.numInputTuples cl_l),
            ∏ k ∈ (Finset.univ : Finset (Fin (LookupChunks.numInputTuples cl_l))).erase j, g k)
          = ∑ j : Fin L.inputExpressions.size,
              ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase j,
                (compress θ (Rconc.input i k) + β) := by
      have hterm : ∀ j : Fin (LookupChunks.numInputTuples cl_l),
          (∏ k ∈ (Finset.univ : Finset (Fin (LookupChunks.numInputTuples cl_l))).erase j, g k)
            = ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase (e j),
                (compress θ (Rconc.input i k) + β) := by
        intro j
        have h1 := prod_erase_equiv e j (fun k => compress θ (Rconc.input i k) + β)
        rw [← h1]
        apply Finset.prod_congr rfl
        intro k _
        simp only [g]
        rw [hinput i hi k]
      calc
        ∑ j : Fin (LookupChunks.numInputTuples cl_l),
            ∏ k ∈ (Finset.univ : Finset (Fin (LookupChunks.numInputTuples cl_l))).erase j, g k
            = ∑ j : Fin (LookupChunks.numInputTuples cl_l),
                ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase (e j),
                  (compress θ (Rconc.input i k) + β) :=
              Finset.sum_congr rfl fun j _ => hterm j
        _ = ∑ j : Fin L.inputExpressions.size,
                ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase j,
                  (compress θ (Rconc.input i k) + β) :=
              Equiv.sum_comp e (fun j =>
                ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase j,
                  (compress θ (Rconc.input i k) + β))
    -- assemble
    change (∑ c' : Fin (LookupChunks.numLookupChunks cl_l), h c' i) *
        (∏ j : Fin L.inputExpressions.size, (compress θ (Rconc.input i j) + β)) =
      ∑ j : Fin L.inputExpressions.size,
        ∏ k ∈ (Finset.univ : Finset (Fin L.inputExpressions.size)).erase j,
          (compress θ (Rconc.input i k) + β)
    rw [← hprod, ← hsum]
    exact hmerge
  -- accumulator
  have hacc : ∀ i < u,
      (Z (i + 1) - Z i - Rconc.sel i * ∑ c : Unit, h' c i) *
          (compress θ (Rconc.table i) + β)
        + mconc i = 0 := by
    intro i hi
    have ha := hrow.accumulator i hi
    have hs : Rconc.sel i = Rcl.sel i := (hsel i (hi.trans_le hun)).symm
    have ht : compress θ (Rconc.table i) = compress θ (Rcl.table i) :=
      (htable i (hi.trans_le hun)).symm
    have hsum_unit : (∑ c : Unit, h' c i)
        = ∑ c : Fin (LookupChunks.numLookupChunks cl_l), h c i := by
      simp [h']
    have hm_i : mconc i = mcl i := hm i
    rw [hs, ht, hsum_unit, hm_i]
    exact ha
  have hrow' : RowIdentities u n (fun _ : Fin L.inputExpressions.size => ())
      Rconc.sel
      (fun i j => compress θ (Rconc.input i j))
      (fun i => compress θ (Rconc.table i))
      mconc β h' Z :=
    { boundary_first := hrow.boundary_first
      boundary_last := hrow.boundary_last
      helper := fun c i hi => by
        have hc : chunkSet (fun _ : Fin L.inputExpressions.size => ()) c
            = (Finset.univ : Finset (Fin L.inputExpressions.size)) := by
          ext j
          simp [chunkSet]
        simpa [hc] using hhelper c i hi
      accumulator := hacc }
  -- the concrete guard
  have hselBool : SelectorBoolean u Rconc := by
    intro i hi
    have hLmem : L ∈ C.cs.lookups := by simp [L]
    have hb := hK.boolean L hLmem ch.user inst w i (hi.trans_le hun)
    have hseq : Rconc.sel i = C.denote ch.user inst w i L.selector := by
      have h1 := lookupRows_sel_eq env ch.user inst w L cl_l hcl_l hω hI i
        (hi.trans_le hun)
      have h2 : Rcl.sel i = C.denote ch.user inst w i L.selector := by
        simp only [Rcl, Logup.lookupRows_sel]
        rw [chunk_selector hcl_l]
      rw [← h1, h2]
    rw [hseq]
    exact hb
  have hguard : u < n ∧ SelectorBoolean u Rconc :=
    ⟨usable_lt_n C, hselBool⟩
  -- unfold the concrete bad set at the same lookup
  unfold logupBetaBad
  rw [Set.mem_iUnion]
  refine ⟨l, ?_⟩
  dsimp only
  rw [dif_pos hguard]
  exact ⟨hnotVals_conc, h', Z, hrow'⟩

/-! ## 6b. Corollaries for the extracted environment -/

/-- `thetaBad` at `extractEnv` is inside the chunked `badTheta` union on the extracted rows. -/
theorem thetaBad_extractEnv_subset_badTheta_chunked
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (θ : Fr p)
    (hθ : θ ∈ thetaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C) :
    ∃ l : Fin C.cs.lookups.size,
      θ ∈ Logup.badTheta C.usable
        (Logup.lookupRows C ch.user inst (extract (P := P) C τ N ms ρ) (cl l)) :=
  thetaBad_subset_badTheta_chunked C ch inst ms ρ
    (extractEnv (P := P) C τ N ms ρ ch.user inst)
    (extract (P := P) C τ N ms ρ) cl hK rfl
    (interpolates_extractEnv_of_keyOf (P := P) hK ms ρ ch.user inst) hcl θ hθ

/-- Chunked `badBeta` at `extract` is inside the concrete `logupBetaBad` at `extractEnv`. -/
theorem badBeta_chunked_subset_logupBetaBad_extractEnv
    {F : Features} {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l))
    (θ β : Fr p)
    (hβ : β ∈ ⋃ l : Fin C.cs.lookups.size,
      Logup.badBeta C.usable C.n (LookupChunks.chunkOf (cl l))
        (Logup.lookupRows C ch.user inst (extract (P := P) C τ N ms ρ) (cl l)) θ
        (fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i))) :
    β ∈ logupBetaBad (extractEnv (P := P) C τ N ms ρ ch.user inst) C θ ρ.poly :=
  badBeta_chunked_subset_logupBetaBad C ch inst ms ρ
    (extractEnv (P := P) C τ N ms ρ ch.user inst)
    (extract (P := P) C τ N ms ρ) cl hK rfl
    (interpolates_extractEnv_of_keyOf (P := P) hK ms ρ ch.user inst) hcl θ β hβ

/-! ## 7. The false direction: a toy counterexample -/

local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The requested inclusion `logupBetaBad ⊆ ⋃ badBeta (chunked)` is false in general:
    one usable row with selector `1`, two inputs of value `0`, table value `1`, multiplicities
    `0`, challenge `β = 0`.  The single-chunk identities hold (`h = 0`, `Z = 0`, because both
    factors vanish), while splitting the two inputs into two chunks gives a simple pole in each
    chunk and no helper exists. -/
theorem not_logupBetaBad_subset_badBeta_chunked_at :
    ∃ (R : Rows (ZMod 11) (Fin 2)) (θ β : ZMod 11),
      β ∈ badBeta 1 2 (fun _ : Fin 2 => ()) R θ (fun _ => 0) ∧
      β ∉ badBeta 1 2 (fun j : Fin 2 => j) R θ (fun _ => 0) := by
  classical
  let R : Rows (ZMod 11) (Fin 2) :=
    { sel := fun _ => 1
      input := fun _ _ => [0]
      table := fun _ => [1] }
  refine ⟨R, 0, 0, ?_, ?_⟩
  · -- single chunk: `badBetaVals` holds
    refine ⟨?_, ?_⟩
    · -- ValuesSatisfied fails: input 0 is not table 1
      intro hsat
      obtain ⟨i', hi', heq⟩ := hsat 0 (by norm_num) (by simp [R]) (0 : Fin 2)
      simp [R, compress] at heq
    · refine ⟨0, fun _ => 0, rfl, rfl, ?_, ?_⟩
      · -- single-chunk helper: both factors vanish
        intro c i hi
        have hc : chunkSet (fun _ : Fin 2 => ()) c = Finset.univ := by
          ext j; simp [chunkSet]
        rw [hc]
        simp [R, compress]
      · -- accumulator
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [R, compress]
  · -- two chunks: no `RowIdentities`
    intro hmem
    unfold badBeta badBetaVals at hmem
    obtain ⟨_, h, Z, hrow⟩ := hmem
    have hc : chunkSet (fun j : Fin 2 => j) (0 : Fin 2) = {0} := by
      ext j
      fin_cases j <;> simp [chunkSet]
    have hH := hrow.helper (0 : Fin 2) 0 (by norm_num)
    rw [hc] at hH
    simp [R, compress] at hH

end Midfall.Security.Assembly
