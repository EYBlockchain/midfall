import Midfall.Proofs.Algebra.Stages.Direct.Helpers
import Midfall.Proofs.Quotient.Direct.Uses

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Store: every word that a gate names has its value

## Purpose
The function of a gate identity reads evaluations, limbs of vectors, tables of products and the
modulus from memory. This file says what these words must be (`GateOk`), that such words are what
the function's helper calls and lines need (`Ready`), and which writes keep them. Layer: algebra
(SPEC §10).

## Main definitions
* `Area.val`: the values of an area: the limbs of a vector, or the entries of a table.
* `Base`: the evaluations and the modulus are in memory.
* `Made a`: **the area `a` is written.** `AreaW a`: its slots.
* `LimbsOk v`: the words where the vector `v` is read have the values of its limbs.
* `Room`: the addresses of the areas and of the key's table are below `2^256`.
* `HelpersIn`: the helpers are in the table of functions.
* `GateOk`: **everything that the gate `g` reads is in memory.**

## Main statements
* `Made.other`: writing one area keeps the others.
* `limbs_ok`: a vector that is read in place, or whose area is made, has its words.
* `GateOk.ready`: **the lines and the calls of the gate can be run** (`Ready`).

## Proof strategy
Two areas do not overlap (`area_apart`). A call needs three facts: the helper is in the table, its
first operand is not 0, and the words of its second operand have their values. The first operand is
an address of the key's table, which starts after the header.

## Assumptions
`Room`, a bound on memory; `HelpersIn`, which the assembled contract gives.

## Not covered
That the section writes the areas: `Stages/Direct/Prepare.lean` and `Stages/Direct/Section.lean`.

## References
`Midfall/Gen/Plan/Direct/Place.lean`; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Quotient.Direct
open Midfall.Assumptions (r)

/-! ### The words -/

/-- **The values of an area**: the limbs of a vector, each with the shift; the entries of a table of
    products. -/
def _root_.Midfall.Gen.Direct.Area.val (ρ : Read → Scal) : Area Scal → Nat → Scal
  | .vec v, i => v.den ρ i
  | .tab t, k => tableDen ρ t.2.1 t.2.2 k

section
variable (D : Placed r) (ρ : Read → Scal)

/-- **The evaluations and the modulus are in memory**: every read has the canonical word of its
    value, and `msm[1]` is `r`. -/
structure Base (σ : Store) : Prop where
  /-- The evaluations and challenges. -/
  reads : ∀ s, σ (.mem "data" (D.dataAt s)) = wd (ρ s)
  /-- The modulus. -/
  modulus : σ (.mem "msm" 1) = rW

/-- **The area `a` is written**: each word has its value. -/
def Made (a : Area Scal) (σ : Store) : Prop :=
  ∀ i < a.size, σ (.mem "msm" (D.areaAt a + i)) = wd (a.val ρ i)

/-- The slots of an area. -/
def AreaW (a : Area Scal) (s : Slot) : Prop := ∃ i < a.size, s = .mem "msm" (D.areaAt a + i)

/-- **The words where the vector `v` is read have the values of its limbs.** -/
def LimbsOk (v : Limbs Scal) (σ : Store) : Prop :=
  ∀ i < v.len, σ (.mem (D.limbAt v i).1 (D.limbAt v i).2) = wd (v.den ρ i)

end

/-- **The addresses of the direct quotient fit a word.** -/
structure Room (D : Placed r) : Prop where
  /-- The table of constants in the key's payload. -/
  table : D.A.vk + 32 * (32 + D.P.tableWords.length) < 2 ^ 256
  /-- The powers of `y` and the areas. -/
  areas : D.A.numer + 32 * (2 + D.P.m + D.areaWords) < 2 ^ 256

/-- **The helpers for the program's sizes are in the table of functions**, as they are printed. -/
structure HelpersIn (F : Fns) (D : Placed r) : Prop where
  /-- `sum_exprs`. -/
  sum : ∀ n ∈ sumSizes D, F.lookup (sumName D n) = some (sumPF D n).sig.2
  /-- `sum_exprs_by_degree`. -/
  degree : ∀ n ∈ degreeSizes D, F.lookup (degreeName D n) = some (degreePF D n).sig.2
  /-- `pair_wise_prod_by_degree`. -/
  product : ∀ n ∈ productSizes D, F.lookup (productName D n.1 n.2) = some (productPF D n).sig.2

/-- **Everything that gate `g` reads is in memory.** -/
structure GateOk (D : Placed r) (ρ : Read → Scal) (g : GateFn Scal) (σ : Store) : Prop
    extends Base D ρ σ where
  /-- The vectors of the sums. -/
  vecs : ∀ v ∈ g.expr.sumVecs, LimbsOk D ρ v σ
  /-- The tables. -/
  tabs : ∀ t ∈ g.expr.tables, Made D ρ (.tab (g.gate, t)) σ

section
variable {D : Placed r} {ρ : Read → Scal} {σ σ' : Store}

/-! ### What a write keeps -/

/-- The words of `Base` stay if neither `data` nor `msm[1]` is written. -/
theorem Base.keep (h : Base D ρ σ) (hd : ∀ i, σ' (.mem "data" i) = σ (.mem "data" i))
    (hr : σ' (.mem "msm" 1) = σ (.mem "msm" 1)) : Base D ρ σ' :=
  ⟨fun s => (hd _).trans (h.reads s), hr.trans h.modulus⟩

/-- `msm[1]` is no word of an area. -/
theorem areaW_one (a : Area Scal) : ¬ AreaW D a (.mem "msm" 1) := by
  rintro ⟨i, -, h⟩
  have := area_start D a
  simp only [Slot.mem.injEq, true_and] at h
  omega

/-- A word of another region is no word of an area. -/
theorem areaW_other {a : Area Scal} {q : RegionName} (h : q ≠ "msm") (i : Nat) :
    ¬ AreaW D a (.mem q i) := by
  rintro ⟨j, -, h'⟩
  exact h (by simpa using congrArg (fun | .mem q _ => q | _ => "") h')

/-- **Writing one area keeps `Base`.** -/
theorem Base.area {a : Area Scal} (h : Base D ρ σ) (hf : ∀ s, ¬ AreaW D a s → σ' s = σ s) :
    Base D ρ σ' :=
  h.keep (fun i => hf _ (areaW_other (by decide) i)) (hf _ (areaW_one a))

/-- **Writing one area keeps the others.** -/
theorem Made.other {a b : Area Scal} (ha : a ∈ D.areas) (hb : b ∈ D.areas) (hab : a ≠ b)
    (hf : ∀ s, ¬ AreaW D a s → σ' s = σ s) (h : Made D ρ b σ) : Made D ρ b σ' := by
  intro i hi
  refine (hf _ ?_).trans (h i hi)
  rintro ⟨j, hj, e⟩
  have := area_apart D ha hb hab
  simp only [Slot.mem.injEq, true_and] at e
  omega

/-- What is written stays if `msm` is not written. -/
theorem Made.keep {a : Area Scal} (hm : ∀ i, σ' (.mem "msm" i) = σ (.mem "msm" i))
    (h : Made D ρ a σ) : Made D ρ a σ' := fun i hi => (hm _).trans (h i hi)

/-- **A vector has its words** if it is read where the evaluations are, or if its area is made. -/
theorem limbs_ok (hb : Base D ρ σ) {v : Limbs Scal}
    (h : D.adjacent v = true ∨ Made D ρ (.vec v) σ) : LimbsOk D ρ v σ := by
  intro i hi
  by_cases ha : D.adjacent v = true
  · have hs : v.shift = none := by
      simp only [Placed.adjacent, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
      exact ha.1
    simp only [Placed.limbAt, ha, ite_true]
    rw [hb.reads, Limbs.den, hs, Option.getD_none, add_zero]
  · simp only [Placed.limbAt, ha]
    exact (h.resolve_left ha) i hi

/-! ### The operands of the helpers -/

/-- A small positive number is not the word 0. -/
theorem word_ne_zero {a : Nat} (h0 : 0 < a) (h : a < 2 ^ 256) : BitVec.ofNat 256 a ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  simp at this
  omega

/-- A coefficient list starts inside the table of constants, or where it ends. -/
theorem runAddr_le {p : ℕ} (D : Placed p) {c : RunKind × List (Fr p)}
    (h : c ∈ D.P.runs) :
    32 * 32 ≤ D.runAddr c ∧ D.runAddr c ≤ D.A.vk + 32 * (32 + D.P.tableWords.length) := by
  have h1 := offsetOf_end (size := fun c : RunKind × List (Fr p) => c.2.length) h
  have h3 : D.P.tableWords.length = (D.P.runs.map fun c => c.2.length).sum + D.P.pool.length := by
    simp [DProgram.tableWords, List.length_flatMap]
  simp only [Placed.runAddr, Placed.constAddr]
  omega

/-- **The address of a coefficient list is not 0.** -/
theorem runAddr_ne (hR : Room D) {c : RunKind × List Scal} (h : c ∈ D.P.runs) :
    BitVec.ofNat 256 (D.runAddr c) ≠ 0 := by
  have h1 := runAddr_le D h
  have h2 := hR.table
  exact word_ne_zero (by omega) (by omega)

/-- **The address of an area is not 0.** -/
theorem areaAddr_ne (hR : Room D) {a : Area Scal} (h : a ∈ D.areas) :
    BitVec.ofNat 256 (D.msmAddr (D.areaAt a)) ≠ 0 := by
  have h1 := area_end D h
  have h2 := hR.areas
  have h3 := area_start D a
  refine word_ne_zero ?_ ?_ <;> simp only [Placed.msmAddr] <;> omega

/-! ### The calls -/

variable {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- A listed size of a linear list. -/
theorem sumSize_mem {cs : List Scal} (h : (RunKind.linear, cs) ∈ D.P.runs) :
    cs.length ∈ sumSizes D := by
  rw [sumSizes, List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

/-- A listed size of a list by degree. -/
theorem degreeSize_mem {cs : List Scal} (h : (RunKind.byDegree, cs) ∈ D.P.runs) :
    cs.length ∈ degreeSizes D := by
  rw [degreeSizes, List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

/-- A listed size of two vectors. -/
theorem productSize_mem {t : Nat × Limbs Scal × Limbs Scal} (h : t ∈ D.P.tables) :
    (t.2.1.len, t.2.2.len) ∈ productSizes D := by
  rw [productSizes, List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.2 ⟨_, h, rfl⟩

/-- **The calls in an expression return the values of its two kinds of sums**, in order, if the
    vectors and tables have their words and the coefficient lists are in the key's table. -/
theorem calls_give (hF : HelpersIn C.F D) (hR : Room D) (hb : Base D ρ σ) (g : Nat)
    (e : DExpr Scal) : (∀ v ∈ e.sumVecs, LimbsOk D ρ v σ) →
      (∀ t ∈ e.tables, Made D ρ (.tab (g, t)) σ) → (∀ c ∈ e.runs, c ∈ D.P.runs) → e.Fitted →
      List.Forall₂ (HelperCall.Gives C env ω σ) (callOf D g e) (holes ρ e) := by
  -- Strategy: induction; a leaf is the theorem about the helper's body, for the words that the
  -- call names.
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb | mul a b iha ihb =>
      intro hv ht hc hl
      refine List.rel_append (iha (fun v h => hv v (List.mem_append_left _ h))
        (fun t h => ht t (List.mem_append_left _ h)) (fun c h => hc c (List.mem_append_left _ h))
        hl.1) (ihb (fun v h => hv v (List.mem_append_right _ h))
        (fun t h => ht t (List.mem_append_right _ h)) (fun c h => hc c (List.mem_append_right _ h))
        hl.2)
  | sum cs v =>
      intro hv _ hc hl
      have hc := hc _ (List.mem_singleton_self _)
      have hw : ∀ i < cs.length, σ (.mem (D.limbAt v i).1 (D.limbAt v i).2) = wd (v.den ρ i) :=
        fun i hi => hv v (List.mem_singleton_self _) i (hl ▸ hi)
      exact .cons ⟨_, hF.sum _ (sumSize_mem hc), fun V =>
        ⟨_, sumBody_sem (at' := D.limbAt v) (a₂ := BitVec.ofNat 256 (D.vecAddr v)) hb.modulus hw
          (runAddr_ne hR hc), by simp [PFn.sig, sumPF, look_cons, DExpr.den]⟩⟩ .nil
  | pairs cs x y =>
      intro _ ht hc hl
      have hc := hc _ (List.mem_singleton_self _)
      have hw : ∀ i < cs.length, σ (.mem "msm" (D.tableAt (g, x, y) i)) = wd (tableDen ρ x y i) :=
        fun i hi => ht (x, y) (List.mem_singleton_self _) i (Nat.lt_of_lt_of_eq hi hl)
      exact .cons ⟨_, hF.degree _ (degreeSize_mem hc), fun V =>
        ⟨_, degreeBody_sem (at' := D.tableAt (g, x, y))
          (a₂ := BitVec.ofNat 256 (D.tableAddr (g, x, y))) hb.modulus hw
          (runAddr_ne hR hc), by simp [PFn.sig, degreePF, look_cons, DExpr.den]⟩⟩ .nil
  | _ => exact fun _ _ _ _ => .nil

/-- **The lines and calls of a gate's function can be run**, if everything it reads is in memory. -/
theorem GateOk.ready {g : GateFn Scal} (h : GateOk D ρ g σ) (hF : HelpersIn C.F D) (hR : Room D)
    (hg : g ∈ D.P.gates) (hl : g.expr.Fitted) :
    Ready C env ω D ρ g.gate σ g.expr.strip where
  reads s _ := h.reads s
  calls := calls_give hF hR h.toBase _ _ (fun v hv => h.vecs v (strip_sumVecs _ hv))
    (fun t ht => h.tabs t (strip_tables _ ht))
    (fun c hc => by
      simp only [DProgram.runs, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨g, hg, strip_runs _ hc⟩) (strip_fitted hl)

end

end Midfall.Proofs.Algebra.Stages.Direct
