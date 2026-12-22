import Midfall.Ir.Blocks.Opening.FEval
import Midfall.Proofs.Algebra.Field.SetValue
import Midfall.Proofs.Algebra.Local

/-!
# Midfall.Proofs.Algebra.Meaning.FEvalSet: the meaning of one point set of `f(x3)`

## Purpose
The meaning of one set's block (`Midfall.Ir.setPC`), for every number of points: it takes
`f_eval = acc` to `f_eval = acc · x2 + setVal`, where `setVal` is the set's term
(`Midfall.Proofs.Algebra.Field.SetValue`), and rejects exactly when the set is not `Good`. The code
is evaluated directly in the field. Layer: algebra (SPEC §3, §11).

## Main definitions
* `Outer W …`: what the set's block reads from the variables outside it.
* `SetWords …`: what it reads from the store and the calldata.

## Main statements
* `dx_runs`, `lbasis_runs`, `prefix_runs`, `back_runs`, `den_runs`, `terms_runs`: the parts of the
  block for two points or more: the values their variables hold.
* `many_sem`, `one_sem`: the two forms of the block's body.
* `set_sem`: **the meaning of one set's block.**

## Proof strategy
Each part is one use of a rule of `Midfall.Proofs.Algebra.Local`, whose invariant says
which field element every variable of the family holds. Facts about earlier variables are carried
over by `Grows`: each part changes only names of its own stems, and that a name has none of these
stems is decided by evaluation. The algebra (prefix products, the barycentric form) is in
`Field/SetValue.lean`.

## Assumptions
Honest precompiles, for `scalar_inv`; the helper's table entry; the words read are words of field
elements (`Outer`, `SetWords`); the set has a point.

## References
SPEC §5.6, §8; deployed contract lines 3032–3182; Rust
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1336-1507`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-! ### What the block reads -/

/-- **The variables a set's block reads from outside**: the modulus, the challenges, the calldata
    position `qp` of the proof's evaluations and the rotation points `rot i`, `i < n`. -/
structure Outer (n : Nat) (rot : Nat → Scal) (x2 x3 : Scal) (qp : U256) (W : Vars) : Prop where
  /-- `r` holds the modulus. -/
  r : look W "r" = some rW
  /-- `x2` holds the challenge. -/
  x2 : Holds W "x2" x2
  /-- `x3` holds the challenge. -/
  x3 : Holds W "x3" x3
  /-- `Q_EVAL_CPTR` holds the calldata position. -/
  qp : look W "Q_EVAL_CPTR" = some qp
  /-- `rot_pt_i` holds the rotation point. -/
  rot : ∀ i < n, Holds W (rotV i) (rot i)

/-- **The words a set's block reads**: from the store `σ`, the set's evaluations `e j`, `j < m`,
    which start at number `off`; from the calldata, the proof's evaluation `q` of set `s`. -/
structure SetWords (P : FEvalPlan) (env : ExecEnv) (σ : Store) (qp : U256) (s off m : Nat)
    (e : Nat → Scal) (q : Scal) : Prop where
  /-- The evaluations at the set's points. -/
  evals : ∀ j < m, σ (.mem "data" (dataIx P.dataA P.evalsA + (off + j))) = wd (e j)
  /-- The proof's evaluation at `x3`. -/
  proof : qW env.calldata qp s = wd q

section
variable {n : Nat} {rot : Nat → Scal} {x2 x3 : Scal} {qp : U256}

/-- The outer variables read the same after a piece of code that changes only names with the stems
    `S`, none of which is a stem of theirs. -/
theorem Outer.grows {S : List String} {A₀ A V : Vars} (h : Outer n rot x2 x3 qp (A₀ ++ V))
    (hg : Grows (In S) A₀ A)
    (hS : ∀ b ∈ ["r", "x2", "x3", "Q_EVAL_CPTR", "rot_pt_"], ¬ In S b := by decide) :
    Outer n rot x2 x3 qp (A ++ V) where
  r := (hg.look V (hS _ (by simp))).trans h.r
  x2 := (hg.look V (hS _ (by simp))).trans h.x2
  x3 := (hg.look V (hS _ (by simp))).trans h.x3
  qp := (hg.look V (hS _ (by simp))).trans h.qp
  rot i hi := (hg.look V fun hc => hS "rot_pt_" (by simp) ((in_idx S _ i).mp hc)).trans (h.rot i hi)

/-- The proof's evaluation, read from the calldata (`proofEvalP`). -/
theorem Outer.proof {env : ExecEnv} {W : Vars} {σ : Store} {s : Nat} {q : Scal}
    (h : Outer n rot x2 x3 qp W) (hq : qW env.calldata qp s = wd q) :
    Ev env W σ (proofEvalP s) q := by
  rw [Ev, ← hq, proofEvalP]
  simp only [PExpr.toAExpr, AExpr.eval, h.qp, Option.getD_some]
  rfl

/-! ### The names of the shared inversion -/

/-- An input's name has the stem of `dx_` or of `lbasis_`. -/
theorem in_inV (S : List String) (m i : Nat) (h : ¬ In S "dx_" ∧ ¬ In S "lbasis_" := by decide) :
    ¬ In S (inV m i) := by
  unfold inV; split <;> rw [in_idx]
  exacts [h.1, h.2]

/-- An inverse's name has the stem of `dx_inv_` or of `lbasis_inv_`. -/
theorem in_invV (S : List String) (m i : Nat)
    (h : In S "dx_inv_" ∧ In S "lbasis_inv_" := by decide) : In S (invV m i) := by
  unfold invV; split <;> rw [in_idx]
  exacts [h.1, h.2]

/-- Different inputs' inverses have different names. -/
theorem invV_inj {m i j : Nat} (h : invV m i = invV m j) : i = j := by
  have hne : ∀ i j, dxiV i ≠ lbiV j := fun i j he => by
    have := congrArg stem he
    rw [stem_idx, stem_idx] at this
    exact absurd this (by decide)
  unfold invV at h
  split at h <;> split at h
  · exact idxName_inj h
  · exact absurd h (hne _ _)
  · exact absurd h.symm (hne _ _)
  · have := idxName_inj h; omega

/-! ### The parts of the block -/

variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store} {A₀ : Vars}

/-- **The differences**: `dx_j` holds `x3 - p_j`. The point `p_j` is `rot (ix.getD j 0)`. -/
theorem dx_runs {ix : List Nat} (hix : ∀ j < ix.length, ix.getD j 0 < n)
    (hO : Outer n rot x2 x3 qp (A₀ ++ V)) : ∃ A, Runs C env ω V σ (dxPC ix) A₀ A ∧
      (∀ j < ix.length, Holds A (dxV j) (x3 - rot (ix.getD j 0))) ∧ Grows (In ["dx_"]) A₀ A :=
  runs_lets "dx_" 0 _ (fun j => x3 - rot (ix.getD j 0)) A₀ ix.length (by simp)
    fun j hj _ hg _ => have hO := hO.grows hg
      .sub hO.r (.var hO.x3) (.var (hO.rot _ (hix j hj)))

/-- **The basis denominators**: `lbasis_j` holds `Π_{k≠j} (p_j - p_k)`. -/
theorem lbasis_runs {ix : List Nat} (hix : ∀ j < ix.length, ix.getD j 0 < n)
    (hO : Outer n rot x2 x3 qp (A₀ ++ V)) : ∃ A, Runs C env ω V σ (lbasisPC ix) A₀ A ∧
      (∀ j < ix.length, Holds A (lbV j) (lbas ix.length (fun j => rot (ix.getD j 0)) j)) ∧
      Grows (In ["lbasis_"]) A₀ A := by
  have hb : ∀ j y, y = lbV j → In ["lbasis_"] y := fun j y hy => by
    rw [hy, in_idx]; decide
  refine runs_up _ (fun k A => (∀ j < k, Holds A (lbV j) (lbas ix.length _ j)) ∧
    Grows (In ["lbasis_"]) A₀ A) ix.length (fun k hk A hA => ?_) A₀ ⟨by simp, .refl _ _⟩
  obtain ⟨A', h₁, h₂, h₃⟩ := runs_acc (C := C) (ω := ω) (V := V) (σ := σ) (lbV k)
    (fun i => pmulr (pv (lbV k)) (psubr (pv (rotV (ix.getD k 0))) (pv (rotV (ix.getD i 0)))))
    (fun c i => c * (rot (ix.getD k 0) - rot (ix.getD i 0))) ((lbV k, wd 1) :: A)
    (others ix.length k) 1 _ (.refl _ _) (.new _ _ _) fun i hi A' c hg hc =>
      have hO := hO.grows ((hA.2.trans (grows_let _ _ _) (fun _ h => h) (hb k)).trans hg
        (fun _ h => h) (hb k))
      .mul hO.r (.var hc) (.sub hO.r (.var (hO.rot _ (hix k hk)))
        (.var (hO.rot _ (hix i (List.mem_range.mp (List.mem_filter.mp hi).1)))))
  refine ⟨A', (Runs.let .one).append h₁, fun j hj => ?_,
    (hA.2.trans (grows_let _ _ _) (fun _ h => h) (hb k)).trans h₃ (fun _ h => h) (hb k)⟩
  by_cases hjk : j = k
  · rw [hjk, lbas, ← others_prod fun i => rot (ix.getD k 0) - rot (ix.getD i 0),
      ← one_mul (List.prod _), ← foldl_mul_prod]
    exact h₂
  · have hne : lbV j ≠ lbV k := fun h => hjk (idxName_inj h)
    exact ((hA.1 j (by omega)).keep (grows_let _ _ _) hne).keep h₃ hne

variable {m : Nat} {a : Nat → Scal}

/-- **The prefix products**: `bp_i` holds `a_0 ⋯ a_i`, where `a_i` is input `i`. -/
theorem prefix_runs (hm : 0 < m) (hr : look (A₀ ++ V) "r" = some rW)
    (hI : ∀ i < 2 * m, Holds A₀ (inV m i) (a i)) : ∃ A, Runs C env ω V σ (prefixPC m) A₀ A ∧
      (∀ i < 2 * m, Holds A (bpV i) (∏ k ∈ Finset.range (i + 1), a k)) ∧
      Grows (In ["bp_"]) A₀ A := by
  have h0 : ∀ y, y = bpV 0 → In ["bp_"] y := fun y hy => by rw [hy, in_idx]; decide
  have hg₀ : Grows (In ["bp_"]) A₀ ((bpV 0, wd (a 0)) :: A₀) := (grows_let _ _ _).mono h0
  obtain ⟨A, h₁, h₂, h₃⟩ := runs_lets (C := C) (env := env) (ω := ω) (V := V) (σ := σ) "bp_" 1
    (fun i => pmulr (pv (bpV i)) (pv (inV m (i + 1)))) (fun i => ∏ k ∈ Finset.range (i + 1), a k)
    ((bpV 0, wd (a 0)) :: A₀) (2 * m - 1)
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa using Holds.new A₀ (bpV 0) (a 0)) fun j hj A hg hA => by
      have hg := hg₀.trans hg (fun _ h => h) fun _ h => h
      rw [Finset.prod_range_succ]
      exact .mul ((hg.look V (by decide)).trans hr) (.var (hA j (by omega)))
        (.var (((hI (j + 1) (by omega)).keep hg (in_inV _ _ _)).own V))
  exact ⟨A, (Runs.let (.var ((hI 0 (by omega)).own V))).append h₁, fun i hi => h₂ i (by omega),
    hg₀.trans h₃ (fun _ h => h) fun _ h => h⟩

/-- **The walk back**: from `bq = (a_0 ⋯ a_{2m-1})⁻¹`, the variable of input `i`'s inverse holds
    `a_i⁻¹`. Hypothesis: the product of the inputs is nonzero. -/
theorem back_runs (hm : 0 < m) (hr : look (A₀ ++ V) "r" = some rW)
    (hI : ∀ i < 2 * m, Holds A₀ (inV m i) (a i))
    (hB : ∀ i < 2 * m, Holds A₀ (bpV i) (∏ k ∈ Finset.range (i + 1), a k))
    (hq : Holds A₀ "bq" (∏ k ∈ Finset.range (2 * m), a k)⁻¹)
    (h0 : ∏ k ∈ Finset.range (2 * m), a k ≠ 0) : ∃ A, Runs C env ω V σ (backPC m) A₀ A ∧
      (∀ i < 2 * m, Holds A (invV m i) (a i)⁻¹) ∧
      Grows (In ["bq", "dx_inv_", "lbasis_inv_"]) A₀ A := by
  -- Strategy: `runs_down`; before group `i` runs, `bq` is the inverse of `a_0 ⋯ a_{i+1}` and the
  -- inverses above `i + 1` are bound. `back_step` is the algebra. The last `let` is input 0.
  have hbq : ∀ y, y = "bq" → In ["bq", "dx_inv_", "lbasis_inv_"] y := by rintro _ rfl; decide
  have hiv : ∀ i y, y = invV m i → In ["bq", "dx_inv_", "lbasis_inv_"] y := by
    rintro i _ rfl; exact in_invV _ _ _
  have hne : ∀ i, "bq" ≠ invV m i := fun i h =>
    absurd (h ▸ in_invV ["dx_inv_", "lbasis_inv_"] m i) (by decide)
  obtain ⟨A, h₁, ⟨h₂, h₃, h₄⟩⟩ := runs_down (C := C) (env := env) (ω := ω) (V := V) (σ := σ)
    (backStepPC m) (fun i A => Holds A "bq" (∏ k ∈ Finset.range (i + 1), a k)⁻¹ ∧
      (∀ k, i < k → k < 2 * m → Holds A (invV m k) (a k)⁻¹) ∧
      Grows (In ["bq", "dx_inv_", "lbasis_inv_"]) A₀ A) (2 * m - 1)
    (fun i hi A ⟨hq, hv, hg⟩ => by
      have hz : ∏ k ∈ Finset.range (i + 2), a k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk => Finset.prod_ne_zero_iff.mp h0 k
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      obtain ⟨e₁, e₂⟩ := back_step a i hz
      have hr' := (hg.look V (by decide)).trans hr
      have hb := (hB i (by omega)).keep hg (not_in_idx i)
      have hs := hg.trans (grows_let A (invV m (i + 1)) (wd (a (i + 1))⁻¹)) (fun _ h => h) (hiv _)
      have hq' := hq.keep (grows_let A (invV m (i + 1)) (wd (a (i + 1))⁻¹)) (hne _)
      have r₁ := Runs.let (C := C) (ω := ω) (x := invV m (i + 1))
        (e₁ ▸ Ev.mul (env := env) (σ := σ) hr' (.var (hq.own V)) (.var (hb.own V)))
      have r₂ := Runs.assign (C := C) (ω := ω) hq'
        (e₂ ▸ Ev.mul (env := env) (σ := σ) ((hs.look V (by decide)).trans hr) (.var (hq'.own V))
          (.var (((hI (i + 1) (by omega)).keep hs (in_inV _ _ _)).own V)))
      refine ⟨_, r₁.append r₂, hq'.set _, fun k hk hk' => ?_,
        hs.trans (grows_assign _ _ _) (fun _ h => h) hbq⟩
      refine Holds.keep ?_ (grows_assign _ _ _) (hne k).symm
      by_cases hki : k = i + 1
      · subst hki; exact .new ..
      · exact (hv k (by omega) hk').keep (grows_let _ _ _) fun h => hki (invV_inj h))
    A₀ ⟨by rwa [Nat.sub_add_cancel (by omega)], fun k _ _ => by omega, .refl _ _⟩
  rw [Finset.prod_range_one] at h₂
  refine ⟨_, h₁.append (Runs.let (.var (h₂.own V))), fun i hi => ?_,
    h₄.trans (grows_let _ _ _) (fun _ h => h) (hiv 0)⟩
  by_cases h : i = 0
  · subst h; exact .new ..
  · exact (h₃ i (by omega) hi).keep (grows_let _ _ _) fun he => h (invV_inj he)

/-- **The inverse of the denominator**: `den_inv` holds the product of the `dx_inv_j`. -/
theorem den_runs (hm : 0 < m) (hr : look (A₀ ++ V) "r" = some rW)
    (hI : ∀ j < m, Holds A₀ (dxiV j) (a j)) : ∃ A, Runs C env ω V σ (denPC m) A₀ A ∧
      Holds A "den_inv" (∏ j ∈ Finset.range m, a j) ∧ Grows (In ["den_inv"]) A₀ A := by
  have hn : ∀ y, y = "den_inv" → In ["den_inv"] y := by rintro _ rfl; decide
  have hg₀ : Grows (In ["den_inv"]) A₀ (("den_inv", wd (a 0)) :: A₀) := (grows_let _ _ _).mono hn
  obtain ⟨A, h₁, h₂, h₃⟩ := runs_acc (C := C) (env := env) (ω := ω) (V := V) (σ := σ) "den_inv"
    (fun j => pmulr (pv "den_inv") (pv (dxiV (j + 1)))) (fun c j => c * a (j + 1))
    (("den_inv", wd (a 0)) :: A₀) (List.range (m - 1)) (a 0) _ (.refl _ _) (.new _ _ _)
    fun j hj A c hg hc => by
      have hg := hg₀.trans hg (fun _ h => h) hn
      have hj := List.mem_range.mp hj
      exact .mul ((hg.look V (by decide)).trans hr) (.var hc)
        (.var (((hI (j + 1) (by omega)).keep hg (not_in_idx _)).own V))
  refine ⟨A, (Runs.let (.var ((hI 0 hm).own V))).append h₁, ?_, hg₀.trans h₃ (fun _ h => h) hn⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.prod_range_succ', mul_comm, ← List.toFinset_range, List.prod_toFinset _
    List.nodup_range, ← foldl_mul_prod]
  exact h₂

/-- **The sum**: `eval` holds `q · den_inv - Σ_j e_j · dx_inv_j · lbasis_inv_j`. -/
theorem terms_runs {P : FEvalPlan} {s off : Nat} {e u v : Nat → Scal} {q d : Scal}
    (hO : Outer n rot x2 x3 qp (A₀ ++ V)) (hw : SetWords P env σ qp s off m e q)
    (hd : Holds A₀ "den_inv" d) (hu : ∀ j < m, Holds A₀ (dxiV j) (u j))
    (hv : ∀ j < m, Holds A₀ (lbiV j) (v j)) : ∃ A, Runs C env ω V σ (termsPC P s off m) A₀ A ∧
      Holds A "eval" (q * d - ∑ j ∈ Finset.range m, e j * u j * v j) ∧
      Grows (In ["eval", "term_"]) A₀ A := by
  have hn : ∀ y, y = "eval" → In ["eval", "term_"] y := by rintro _ rfl; decide
  have ht : ∀ j y, y = termV j → In ["eval", "term_"] y := fun j y h => by
    rw [h, in_idx]; decide
  have hq := hO.proof (σ := σ) hw.proof
  obtain ⟨A, h₁, h₂, h₃⟩ := runs_up (C := C) (env := env) (ω := ω) (V := V) (σ := σ)
    (termPC P off) (fun k A => Holds A "eval" (q * d - ∑ j ∈ Finset.range k, e j * u j * v j) ∧
      Grows (In ["eval", "term_"]) A₀ A) m
    (fun k hk A ⟨hA, hg⟩ => by
      have hr := (hg.look V (by decide)).trans hO.r
      have hs := hg.trans (grows_let A (termV k) (wd (e k * u k * v k))) (fun _ h => h) (ht k)
      have hne : "eval" ≠ termV k := fun h => absurd (stem_idx "term_" k ▸ congrArg stem h)
        (by decide)
      have hA' := hA.keep (grows_let A (termV k) (wd (e k * u k * v k))) hne
      have he : Ev env (A ++ V) σ (setEvalP P (off + k)) (e k) := hw.evals k hk
      have r₁ := Runs.let (C := C) (ω := ω) (V := V) (x := termV k)
        (.mul hr (.mul hr he (.var (((hu k hk).keep hg (not_in_idx k)).own V)))
          (.var (((hv k hk).keep hg (not_in_idx k)).own V)))
      have r₂ := Runs.assign (C := C) (ω := ω) (V := V) hA'
        (Ev.sub (env := env) (σ := σ) ((hs.look V (by decide)).trans hO.r) (.var (hA'.own V))
          (.var ((Holds.new A (termV k) (e k * u k * v k)).own V)))
      refine ⟨_, r₁.append r₂, ?_, hs.trans (grows_assign _ _ _) (fun _ h => h) hn⟩
      rw [Finset.sum_range_succ, ← sub_sub]
      exact hA'.set _)
    (("eval", wd (q * d)) :: A₀) ⟨by simpa using Holds.new A₀ "eval" (q * d),
      (grows_let _ _ _).mono hn⟩
  exact ⟨A, (Runs.let (.mul hO.r hq (.var (hd.own V)))).append h₁, h₂, h₃⟩

/-! ### The two forms of the block -/

/-- **Only the frame of `scalar_inv` changed** in the store. -/
def SameData (σ σ' : Store) : Prop := ∀ k, (∀ i, k ≠ .mem "fr" i) → σ' k = σ k

/-- The words read are unchanged when only the frame of `scalar_inv` changed. -/
theorem SetWords.same {P : FEvalPlan} {s off : Nat} {e : Nat → Scal} {q : Scal} {σ' : Store}
    (h : SetWords P env σ qp s off m e q) (hσ : SameData σ σ') :
    SetWords P env σ' qp s off m e q :=
  ⟨fun j hj => (hσ _ fun i => by simp).trans (h.evals j hj), h.proof⟩

/-- **The Horner step** `f_eval := f_eval · x2 + eval`: an assignment to an outer variable. -/
theorem horner_sem {A : Vars} {acc t : Scal} (hO : Outer n rot x2 x3 qp (A ++ V))
    (hf : Holds V "f_eval" acc) (hA : look A "f_eval" = none) (ht : Holds A "eval" t) :
    semL C env ω (toACodeL [hornerPC]) (A ++ V) σ =
      .next (A ++ vset V "f_eval" (wd (acc * x2 + t))) σ := by
  have hf' : Holds (A ++ V) "f_eval" acc := by rw [Holds] at hf ⊢; rw [look_append, hA, hf]; rfl
  have h : Ev env (A ++ V) σ _ (acc * x2 + t) :=
    .add hO.r (.mul hO.r (.var hf') (.var hO.x2)) (.var (ht.own V))
  rw [hornerPC, toACodeL, toACodeL, semL_single, PCode.toACode, ACode.sem, ← vset_outer V _ hA]
  exact congrArg (fun w => Res.next (vset (A ++ V) "f_eval" w) σ) h

variable {Pc : Precompiles} {product : Midfall.Yul.PairingProduct} {P : FEvalPlan}
  {ix : List Nat} {s off site : Nat} {e : Nat → Scal} {q acc : Scal}

/-- **What a set's block must do**, for its body `cs`: from the outer variables `V` with
    `f_eval = acc`, on a good set it ends normally with `f_eval = acc · x2 + setVal`, its own
    variables `A` in front and only the frame of `scalar_inv` changed in the store; on any other
    set it rejects. -/
def SetDoes (C : Ctx) (env : ExecEnv) (Pc : Precompiles) (V : Vars) (σ : Store)
    (cs : List PCode) (m : Nat) (p e : Nat → Scal) (q x2 x3 acc : Scal) : Prop :=
  (Good m p x3 → ∃ A σ', semL C env (Oracle.ordinary Pc) (toACodeL cs) V σ =
    .next (A ++ vset V "f_eval" (wd (acc * x2 + setVal m p e q x3))) σ' ∧ SameData σ σ') ∧
  (¬ Good m p x3 → semL C env (Oracle.ordinary Pc) (toACodeL cs) V σ = .reject)

/-- The names the block for two points or more declares, by stem. -/
def setStems : List String :=
  ["dx_", "lbasis_", "bp_", "bq", "dx_inv_", "lbasis_inv_", "den_inv", "eval", "term_"]

/-- **The block for two points or more** (the proof needs one point only): the parts in order, one
    call of `scalar_inv`. -/
theorem many_sem (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) (hm : 0 < ix.length)
    (hix : ∀ j < ix.length, ix.getD j 0 < n) (hO : Outer n rot x2 x3 qp V)
    (hf : Holds V "f_eval" acc) (hw : SetWords P env σ qp s off ix.length e q) :
    SetDoes C env Pc V σ (manyPC P s off site ix) ix.length (fun j => rot (ix.getD j 0)) e q
      x2 x3 acc := by
  -- Strategy: (1) the differences, the basis denominators, the prefix products: the shared
  -- inversion's argument holds the product of all inputs; (2) that product is 0 exactly when the
  -- set is not good, and then the call rejects; (3) otherwise the walk back, the denominator and
  -- the sum; (4) the sum is `setVal` (`barycentric`), and the Horner step.
  -- (1)
  obtain ⟨A₁, r₁, v₁, g₁⟩ := dx_runs (C := C) (env := env) (ω := Oracle.ordinary Pc) (σ := σ)
    (A₀ := []) hix hO
  have hO₁ := Outer.grows (A₀ := []) hO g₁
  obtain ⟨A₂, r₂, v₂, g₂⟩ := lbasis_runs (C := C) (env := env) (ω := Oracle.ordinary Pc) (σ := σ)
    hix hO₁
  have hO₂ := hO₁.grows g₂
  have hI : ∀ i < 2 * ix.length, Holds A₂ (inV ix.length i)
      (invIn ix.length (fun j => rot (ix.getD j 0)) x3 i) := fun i hi => by
    unfold inV invIn; split
    · exact (v₁ i ‹_›).keep g₂ (not_in_idx i)
    · exact v₂ _ (by omega)
  obtain ⟨A₃, r₃, v₃, g₃⟩ := prefix_runs (C := C) (env := env) (ω := Oracle.ordinary Pc) (σ := σ)
    hm hO₂.r hI
  have r₁₃ := (r₁.append r₂).append r₃
  have hz := v₃ (2 * ix.length - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hz
  have hcall := si_field hP env hF "bq" (bpV (2 * ix.length - 1)) site σ (hz.own V)
  -- (2)
  have hgood := prod_ne_zero_iff_good ix.length (fun j => rot (ix.getD j 0)) x3
  have hcode := (semL_append_next (V := V)
    (toACodeL (siCallPC "bq" (bpV (2 * ix.length - 1)) site P.siA
    :: (backPC ix.length ++ denPC ix.length ++ termsPC P s off ix.length ++ [hornerPC])))
    r₁₃).trans (semL_reject_or _ hcall)
  rw [← toACodeL_append, show dxPC ix ++ lbasisPC ix ++ prefixPC ix.length ++ _ :: _ =
    manyPC P s off site ix by simp [manyPC]] at hcode
  rw [SetDoes, hcode]
  refine ⟨fun hg => ?_, fun hg => by rw [ite_eq_left (not_not.mp fun h => hg (hgood.mp h))]⟩
  -- (3)
  have h0 := hgood.mpr hg
  rw [ite_eq_right h0]
  have g₄ : Grows (In ["bq"]) A₃ (("bq", wd (∏ k ∈ Finset.range (2 * ix.length),
      invIn ix.length (fun j => rot (ix.getD j 0)) x3 k)⁻¹) :: A₃) :=
    (grows_let _ _ _).mono (by rintro _ rfl; decide)
  have hO₄ := (hO₂.grows g₃).grows g₄
  obtain ⟨A₅, r₅, v₅, g₅⟩ := back_runs (C := C) (env := env) (ω := Oracle.ordinary Pc)
    (σ := invStore σ _) hm hO₄.r
    (fun i hi => ((hI i hi).keep g₃ (in_inV _ _ _)).keep g₄ (in_inV _ _ _))
    (fun i hi => (v₃ i hi).keep g₄ (not_in_idx i)) (.new _ _ _) h0
  have hdxi : ∀ j < ix.length, Holds A₅ (dxiV j) (x3 - rot (ix.getD j 0))⁻¹ := fun j hj => by
    simpa [invV, invIn, hj] using v₅ j (by omega)
  have hlbi : ∀ j < ix.length, Holds A₅ (lbiV j)
      (lbas ix.length (fun j => rot (ix.getD j 0)) j)⁻¹ := fun j hj => by
    simpa [invV, invIn] using v₅ (ix.length + j) (by omega)
  have hO₅ := hO₄.grows g₅
  obtain ⟨A₆, r₆, v₆, g₆⟩ := den_runs (C := C) (env := env) (ω := Oracle.ordinary Pc)
    (σ := invStore σ _) hm hO₅.r hdxi
  have hsame : SameData σ (invStore σ (∏ k ∈ Finset.range (2 * ix.length),
      invIn ix.length (fun j => rot (ix.getD j 0)) x3 k)) := fun k h => invStore_ne σ _ h
  obtain ⟨A₇, r₇, v₇, g₇⟩ := terms_runs (C := C) (ω := Oracle.ordinary Pc) (hO₅.grows g₆)
    (hw.same hsame) v₆ (fun j hj => (hdxi j hj).keep g₆ (not_in_idx j))
    (fun j hj => (hlbi j hj).keep g₆ (not_in_idx j))
  -- (4)
  have hall : Grows (In setStems) [] A₇ := by
    have h₁₂ := Grows.trans (N := In setStems) g₁ g₂ (fun _ h => h.mono) fun _ h => h.mono
    have h₁₄ := (h₁₂.trans g₃ (fun _ h => h) fun _ h => h.mono).trans g₄ (fun _ h => h)
      fun _ h => h.mono
    exact ((h₁₄.trans g₅ (fun _ h => h) fun _ h => h.mono).trans g₆ (fun _ h => h)
      fun _ h => h.mono).trans g₇ (fun _ h => h) fun _ h => h.mono
  rw [barycentric _ _ _ _ _ hg] at v₇
  refine ⟨A₇, _, ?_, hsame⟩
  rw [toACodeL_append]
  exact (semL_append_next (V := (("bq", _) :: A₃) ++ V) _ ((r₅.append r₆).append r₇)).trans
    (horner_sem ((hO₅.grows g₆).grows g₇) hf (hall _ (by decide)) v₇)

/-- **The block for one point**: `eval = (q - e_0) / (x3 - p_0)`. -/
theorem one_sem (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) {i : Nat} (hi : i < n)
    (hO : Outer n rot x2 x3 qp V) (hf : Holds V "f_eval" acc)
    (hw : SetWords P env σ qp s off 1 e q) :
    SetDoes C env Pc V σ (onePC P s off site i) 1 (fun _ => rot i) e q x2 x3 acc := by
  have r₁ := Runs.let (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V) (σ := σ) (A := [])
    (x := "dx0") (.sub hO.r (.var hO.x3) (.var (hO.rot i hi)))
  have hcall := si_field hP env hF "dx0_inv" "dx0" site σ ((Holds.new [] "dx0" (x3 - rot i)).own V)
  have hcode : semL C env (Oracle.ordinary Pc) (toACodeL (onePC P s off site i)) V σ = ite .. :=
    (semL_append_next (V := V) (toACodeL (onePC P s off site i).tail) r₁).trans
      (semL_reject_or _ hcall)
  rw [SetDoes, hcode, good_one, setVal_one]
  refine ⟨fun hg => ?_, fun hg => by rw [ite_eq_left (not_not.mp hg)]⟩
  rw [ite_eq_right hg]
  have hs : SameData σ (invStore σ (x3 - rot i)) := fun k h => invStore_ne σ _ h
  have hw := hw.same hs
  let A : Vars := [("dx0_inv", wd (x3 - rot i)⁻¹), ("dx0", wd (x3 - rot i))]
  have g : Grows (In ["dx0", "dx0_inv"]) [] A :=
    ((grows_let [] _ _).mono (by rintro _ rfl; decide)).trans (grows_let _ _ _) (fun _ h => h)
      (by rintro _ rfl; decide)
  have hO' := Outer.grows (A₀ := []) hO g
  have he : Ev env (A ++ V) (invStore σ (x3 - rot i)) (setEvalP P off) (e 0) :=
    hw.evals 0 Nat.one_pos
  have r₂ := Runs.let (C := C) (ω := Oracle.ordinary Pc) (x := "eval") (Ev.mul hO'.r
    (.sub hO'.r (hO'.proof hw.proof) he) (.var ((Holds.new _ "dx0_inv" _).own V)))
  have g' := g.trans (grows_let _ "eval" (wd ((q - e 0) * (x3 - rot i)⁻¹)))
    (N := In ["dx0", "dx0_inv", "eval"]) (fun _ h => h.mono) (by rintro _ rfl; decide)
  exact ⟨_, _, (semL_append_next (a := toACodeL [_]) (toACodeL [hornerPC]) r₂).trans
    (horner_sem (Outer.grows (A₀ := []) hO g') hf (g' _ (by decide)) (.new _ _ _)), hs⟩

/-- **The meaning of one set's block.**

    In words: from variables with `f_eval = acc`, the block of a non-empty set of points
    `p_j = rot (ix.getD j 0)` ends normally with only `f_eval` changed, to `acc · x2 + setVal`, when
    the points are distinct and `x3` is none of them, and rejects otherwise.

    Hypotheses: `hP`, honest precompiles; `hF`, the helper's entry; `hm`, a point; `hix`, the
    rotation indices are those of declared points; `hO`, `hf`, `hw`, the words read.

    What it does not say: which words of the frame of `scalar_inv` remain.

    Used by `Midfall.Proofs.Algebra.sets_sem`. -/
theorem set_sem (hP : Midfall.Spec.HonestPrecompiles Pc product)
    (hF : C.F.lookup "scalar_inv" = some (siSig P.siA).2) (hm : 0 < ix.length)
    (hix : ∀ j < ix.length, ix.getD j 0 < n) (hO : Outer n rot x2 x3 qp V)
    (hf : Holds V "f_eval" acc) (hw : SetWords P env σ qp s off ix.length e q) :
    (Good ix.length (fun j => rot (ix.getD j 0)) x3 → ∃ σ',
      (setPC P s off site ix).toACode.sem C env (Oracle.ordinary Pc) V σ =
        .next (vset V "f_eval" (wd (acc * x2 +
          setVal ix.length (fun j => rot (ix.getD j 0)) e q x3))) σ' ∧ SameData σ σ') ∧
    (¬ Good ix.length (fun j => rot (ix.getD j 0)) x3 →
      (setPC P s off site ix).toACode.sem C env (Oracle.ordinary Pc) V σ = .reject) := by
  have h : SetDoes C env Pc V σ (if ix.length = 1 then onePC P s off site (ix.getD 0 0)
      else manyPC P s off site ix) ix.length (fun j => rot (ix.getD j 0)) e q x2 x3 acc := by
    split
    · rename_i h1
      have h := one_sem (site := site) hP hF (hix 0 hm) hO hf (h1 ▸ hw)
      have hp : ∀ j < ix.length, rot (ix.getD j 0) = rot (ix.getD 0 0) := fun j hj => by
        rw [show j = 0 by omega]
      have hgood : Good 1 (fun _ => rot (ix.getD 0 0)) x3 ↔
          Good ix.length (fun j => rot (ix.getD j 0)) x3 := by rw [h1, good_one, good_one]
      rw [SetDoes, hgood, setVal_one] at h
      rwa [SetDoes, h1, setVal_one, ← h1]
    · exact many_sem hP hF hm hix hO hf hw
  have hs : (setPC P s off site ix).toACode.sem C env (Oracle.ordinary Pc) V σ =
      blockRes V (semL C env (Oracle.ordinary Pc) (toACodeL (if ix.length = 1
        then onePC P s off site (ix.getD 0 0) else manyPC P s off site ix)) V σ) := by
    rw [setPC, PCode.toACode, PCode.toACode, PCode.toACode, ACode.sem]
  rw [hs]
  refine ⟨fun hg => ?_, fun hg => by rw [h.2 hg]; rfl⟩
  obtain ⟨A, σ', h', hσ⟩ := h.1 hg
  exact ⟨σ', by rw [h', blockRes_next, restoreV_own _ _ _ (vset_length ..)], hσ⟩

end

end Midfall.Proofs.Algebra
