import Midfall.Proofs.Algebra.Stages.Opening.Powers

/-!
# Midfall.Proofs.Algebra.Stages.Opening.EvalRow: the batched evaluations of a set, unrolled form

## Purpose
A sub-block 3 of the opening section computes, for one point set and each of its rotations, the sum
of the evaluations of the set's polynomials, each times a power of `x1`. This file has the parts
that the two printed forms share, and the straight-line form (fewer than four polynomials). Layer:
algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `schedSet`: the schedule's set of a set of the plan.
* `evT`: one claimed value. `partT`: **the sum over the first `m` polynomials.**
* `Sums`: the variables `q_eval_set_k` hold given values.
* `RepEvalsIn`: what a sub-block 3 reads.

## Main statements
* `set_nonempty`, `sets_pos`, `coms_le_x1Count`: facts of an accepted plan (`OpenShape.wf`).
* `setEvalT_getD`: the typed batched evaluations are the full sums.
* `seed_runs`: the start, with the first polynomial. `addRow`: **one more polynomial in all sums.**
  `persist_sem`: the stores at the end.
* `evalSet_unrolled_refines`: **the straight-line form computes `setEvalT`.**

## Proof strategy
The invariant is `Sums` for `partT … m`, for `m = 1` after the start and one more after each group
of assignments. The block writes last, so nothing it reads can change before.

## Assumptions
`OpenShape.wf`: no set is empty.

## Not covered
The loop form: EvalLoop.lean. All sets: EvalSets.lean.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1010-1157`; deployed contract lines 2837–3018;
`Midfall/Ir/Blocks/Opening/EvalSets.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet comRef evalRef)

/-! ### The plan's set and the schedule's set -/

/-- The schedule's set of the plan's set `S`: the same rotations, and each polynomial with the
    addresses of its commitment and of its evaluations. -/
def schedSet (p : Plan) (S : PointSet) : OpeningSet :=
  { rots := S.rots
    coms := S.coms.map fun c =>
      { com := comRef p.addresses p.protocol c
        evals := S.rots.map (evalRef p.addresses p.protocol c) } }

/-- The sets of the schedule are those of the plan, one by one. -/
theorem sched_sets (p : Plan) : p.opening.sets = p.sets.map (schedSet p) := rfl

/-- The set number `s` of the schedule, from that of the plan. -/
theorem schedSet_eq {p : Plan} {s : ℕ} {S : PointSet} {T : OpeningSet}
    (hS : p.sets[s]? = some S) (hT : p.opening.sets[s]? = some T) : T = schedSet p S := by
  rw [sched_sets, List.getElem?_map, hS] at hT
  exact (Option.some.inj hT).symm

/-- **Every point set has a rotation and a polynomial** (`OpenShape.wf`). -/
theorem set_nonempty {p : Plan} (hs : OpenShape p) {S : PointSet} (hS : S ∈ p.sets) :
    0 < S.rots.length ∧ 0 < S.coms.length := by
  have h := hs.wf
  simp only [OpeningSchedule.wf, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, -⟩ := h.1.1.1.2 (schedSet p S) (by
    rw [sched_sets]; exact List.mem_map_of_mem hS)
  constructor
  · cases hr : S.rots with
    | nil => simp [schedSet, hr] at h₁
    | cons => simp
  · cases hc : S.coms with
    | nil => simp [schedSet, hc] at h₂
    | cons => simp

/-- **There is a point set** (`OpenShape.wf`). -/
theorem sets_pos {p : Plan} (hs : OpenShape p) : 0 < p.sets.length := by
  have h := hs.wf
  simp only [OpeningSchedule.wf, Bool.and_eq_true, Bool.not_eq_true'] at h
  have h' := h.1.1.1.1
  rw [sched_sets] at h'
  cases hp : p.sets with
  | nil => simp [hp] at h'
  | cons => simp

/-- **There is a power of `x1` for each polynomial of a set.** -/
theorem coms_le_x1Count {p : Plan} {S : PointSet} (hS : S ∈ p.sets) :
    S.coms.length ≤ p.opening.x1Count := by
  refine (le_foldl_max _ 0).2 _ ?_
  rw [sched_sets, List.map_map]
  exact List.mem_map.mpr ⟨S, hS, by simp [schedSet]⟩

/-! ### The sums -/

section
variable {G : Type}

/-- The claimed value of polynomial `i` of the set at its rotation number `k`. -/
def evT (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (S : PointSet) (i k : ℕ) : Fr r :=
  evalT p rd q (S.coms.getD i none) (S.rots.getD k 0)

/-- **The sum at rotation number `k`, over the first `m` polynomials of the set.** -/
def partT (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (S : PointSet) (m k : ℕ) : Fr r :=
  ((List.range m).map fun i => powT (cutT p) rd.x1 i * evT p rd q S i k).sum

/-- The sums start with the first polynomial, whose power is 1. -/
theorem partT_one (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (S : PointSet) (k : ℕ) :
    partT p rd q S 1 k = evT p rd q S 0 k := by simp [partT, powT_zero]

/-- One more polynomial, in the order of the factors in the code. -/
theorem partT_succ (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (S : PointSet) (m k : ℕ) :
    partT p rd q S (m + 1) k =
      partT p rd q S m k + evT p rd q S m k * powT (cutT p) rd.x1 m := by
  simp [partT, List.range_succ, mul_comm]

/-- **The typed batched evaluations are the full sums.** -/
theorem setEvalT_getD (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (S : PointSet) :
    (setEvalT p rd q S).length = S.rots.length ∧ ∀ k < S.rots.length,
      (setEvalT p rd q S).getD k 0 = partT p rd q S S.coms.length k := by
  refine ⟨by simp [setEvalT], fun k hk => ?_⟩
  have h : (setEvalT p rd q S).getD k 0 = (S.coms.zipIdx.map fun (c, i) =>
      powT (cutT p) rd.x1 i * evalT p rd q c (S.rots.getD k 0)).sum := by
    rw [getD_lt _ _ (by simpa [setEvalT] using hk), getD_lt _ _ hk]
    simp [setEvalT]
  rw [h, zipIdx_map_range _ none]
  rfl

/-! ### The code -/

variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store}

/-- **The variables of the sums**: `q_eval_set_k` holds `a k` for `k < n`, and the block's other
    variables are those of `A₀`. -/
def Sums (n : ℕ) (a : ℕ → Fr r) (A₀ A : Vars) : Prop :=
  (∀ k < n, Holds A (OpeningSchedule.qName k) (a k)) ∧ Grows (In ["q_eval_set_"]) A₀ A

/-- **One more polynomial in all sums**: `q_eval_set_k += e_k · pow`. The values of `e_k` and `pow`
    may use every variable except the sums. -/
theorem addRow (n : ℕ) (e : ℕ → PExpr) (w : PExpr) (a b : ℕ → Fr r) (c : Fr r) {A₀ A : Vars}
    (hr : ∀ A', Grows (In ["q_eval_set_"]) A₀ A' → look (A' ++ V) "r" = some rW)
    (he : ∀ k < n, ∀ A', Grows (In ["q_eval_set_"]) A₀ A' → Ev env (A' ++ V) σ (e k) (b k))
    (hw : ∀ A', Grows (In ["q_eval_set_"]) A₀ A' → Ev env (A' ++ V) σ w c)
    (h : Sums n a A₀ A) :
    ∃ A', Runs C env ω V σ ((List.range n).map fun k => OpeningSchedule.addEvalPC k (e k) w) A A' ∧
      Sums n (fun k => a k + b k * c) A₀ A' ∧ A'.map Prod.fst = A.map Prod.fst := by
  obtain ⟨A', h₁, h₂, h₃, h₄⟩ := runs_up (C := C) (env := env) (ω := ω) (V := V) (σ := σ)
    (fun k => [OpeningSchedule.addEvalPC k (e k) w])
    (fun m A' => (∀ k < n, Holds A' (OpeningSchedule.qName k)
        (if k < m then a k + b k * c else a k)) ∧ Grows (In ["q_eval_set_"]) A₀ A' ∧
      A'.map Prod.fst = A.map Prod.fst) n (fun m hm A ⟨hA, hg, hN⟩ => by
        have hmv := hA m hm
        rw [ite_eq_right (Nat.lt_irrefl m)] at hmv
        refine ⟨_, Runs.assign hmv (.add (hr A hg) (.var (hmv.own V))
          (.mul (hr A hg) (he m hm A hg) (hw A hg))), fun k hk => ?_, hg.trans (grows_assign _ _ _)
            (fun _ h => h) (fun y hy => hy ▸ (in_idx _ _ _).mpr ⟨_, by simp, rfl⟩),
          (vset_names _ _ _).trans hN⟩
        by_cases hkm : k = m
        · subst hkm
          rw [ite_eq_left (Nat.lt_succ_self k)]
          exact hmv.set _
        · have hk' := (hA k hk).keep (grows_assign A (OpeningSchedule.qName m)
            (wd (a m + b m * c))) fun he => hkm (idxName_inj he)
          have hi : k < m + 1 ↔ k < m := by omega
          simpa only [hi] using hk')
    A ⟨by simpa using h.1, h.2, rfl⟩
  refine ⟨A', by rw [List.map_eq_flatMap]; exact h₁, ⟨fun k hk => ?_, h₃⟩, h₄⟩
  have := h₂ k hk
  rwa [ite_eq_left hk] at this

/-! ### The parts that both forms share -/

/-- **What a sub-block 3 reads**: the powers of `x1` and the evaluations. -/
def RepEvalsIn (p : Plan) (a : Reads (Fr r) G × Quot (Fr r)) (σ : Store) : Prop :=
  RepX1 p a.1.x1 σ ∧ EvalsAt p a.1 a.2 σ

variable {p : Plan} {rd : Reads (Fr r) G} {q : Quot (Fr r)} {S : PointSet}

/-- The slot of an evaluation of the set holds its value. -/
theorem evT_at (hS : S ∈ p.sets) (hE : EvalsAt p rd q σ) {i k : ℕ} (hi : i < S.coms.length)
    (hk : k < S.rots.length) :
    σ (.mem "data" (dataIx p.opening.challengeMptr (p.opening.evalAt (evalRef p.addresses
      p.protocol (S.coms.getD i none) (S.rots.getD k 0))))) = wd (evT p rd q S i k) :=
  hE S hS _ (by rw [getD_lt _ _ hi]; exact List.getElem_mem hi) _
    (by rw [getD_lt _ _ hk]; exact List.getElem_mem hk)

/-- **The start of the sums**: the evaluations of the first polynomial. -/
theorem seed_runs (hS : S ∈ p.sets) (hE : EvalsAt p rd q σ) (hM : 0 < S.coms.length) (A₀ : Vars) :
    ∃ A, Runs C env ω V σ (p.opening.seedPC (schedSet p S)) A₀ A ∧
      Sums S.rots.length (partT p rd q S 1) A₀ A := by
  have hf : (schedSet p S).firstEvals =
      S.rots.map (evalRef p.addresses p.protocol (S.coms.getD 0 none)) := by
    unfold OpeningSet.firstEvals schedSet
    cases hc : S.coms with
    | nil => rw [hc] at hM; exact absurd hM (Nat.lt_irrefl 0)
    | cons c l => simp
  obtain ⟨A, h₁, h₂, h₃⟩ := runs_lets (C := C) (env := env) (ω := ω) (V := V) (σ := σ)
    "q_eval_set_" 0 (fun k => p.opening.evalLd (evalRef p.addresses p.protocol (S.coms.getD 0 none)
      (S.rots.getD k 0))) (partT p rd q S 1) A₀ S.rots.length (by simp)
    (fun k hk A _ _ => by rw [Nat.add_zero, partT_one]; exact evT_at hS hE hM hk)
  refine ⟨A, ?_, by simpa using h₂, h₃⟩
  have hn : ∀ k < S.rots.length, (S.rots.map (evalRef p.addresses p.protocol
      (S.coms.getD 0 none))).getD k .linearization =
        evalRef p.addresses p.protocol (S.coms.getD 0 none) (S.rots.getD k 0) := fun k hk => by
    rw [getD_lt _ _ (by simpa using hk), getD_lt _ _ hk, List.getElem_map]
  unfold OpeningSchedule.seedPC
  rw [hf, zipIdx_map_range _ .linearization, List.length_map]
  refine Eq.mp (congrArg (fun l => Runs C env ω V σ l A₀ A) ?_) h₁
  exact List.map_congr_left fun k hk => by rw [hn k (List.mem_range.mp hk)]; rfl

/-- The evaluations of the polynomials after the first, as code over the positions. -/
theorem schedSet_rows (f : ℕ → EvalRef → ℕ → PCode) :
    ((schedSet p S).coms.zipIdx.drop 1).flatMap (fun (c, i) =>
      c.evals.zipIdx.map fun (e, k) => f i e k) =
    (List.range (S.coms.length - 1)).flatMap fun i => (List.range S.rots.length).map fun k =>
      f (i + 1) (evalRef p.addresses p.protocol (S.coms.getD (i + 1) none)
        (S.rots.getD k 0)) k := by
  rw [zipIdx_drop_one ⟨comRef p.addresses p.protocol none, []⟩, List.flatMap_map]
  have hl : (schedSet p S).coms.length = S.coms.length := by simp [schedSet]
  rw [hl]
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i + 1 < S.coms.length := by have := List.mem_range.mp hi; omega
  have he : ((schedSet p S).coms.getD (i + 1) ⟨comRef p.addresses p.protocol none, []⟩).evals =
      S.rots.map (evalRef p.addresses p.protocol (S.coms.getD (i + 1) none)) := by
    rw [getD_lt _ _ (by omega), getD_lt _ _ hi']
    simp [schedSet]
  dsimp only
  rw [he, zipIdx_map_range _ .linearization, List.length_map]
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  rw [getD_lt _ _ (by simpa using hk'), getD_lt _ _ hk', List.getElem_map]

/-- The read of a power of `x1`. -/
theorem winLd_pow {x1 : Fr r} (h : RepX1 p x1 σ) (W : Vars) {i : ℕ} (hi : i < p.opening.x1Count) :
    Ev env W σ (p.opening.winLd .x1Powers i) (powT (cutT p) x1 i) := h i hi

/-- **The end**: the full sums are stored in the window, after those of the sets before. -/
theorem persist_sem {s : ℕ} {A : Vars} (h : ∀ k < S.rots.length,
      Holds A (OpeningSchedule.qName k) (partT p rd q S S.coms.length k)) :
    ∃ τ, semL C env ω (toACodeL (p.opening.persistPC s (schedSet p S))) (A ++ V) σ =
        .next (A ++ V) τ ∧ RepSetEval p s (setEvalT p rd q S) τ ∧
      ∀ j, ¬ regionW "data" (p.opening.ix .qEvalSet + p.opening.evalOff s) S.rots.length j →
        τ j = σ j := by
  obtain ⟨τ, h₁, h₂, h₃⟩ := stores_sem (C := C) (env := env) (ω := ω) "data"
    (p.opening.ix .qEvalSet + p.opening.evalOff s) S.rots.length
    (fun k => pv (OpeningSchedule.qName k)) (fun k => wd (partT p rd q S S.coms.length k)) (A ++ V)
    (fun k => p.opening.winSt .qEvalSet (p.opening.evalOff s + k) (pv (OpeningSchedule.qName k)))
    (fun k => ⟨_, by rw [Nat.add_assoc]; rfl⟩) (fun k hk τ => Ev.var ((h k hk).own V)) σ
  obtain ⟨hl, hv⟩ := setEvalT_getD p rd q S
  refine ⟨τ, h₁, fun k hk => ?_, fun j hj => h₃ j fun k hk he => hj ⟨k, hk, he⟩⟩
  rw [hl] at hk
  rw [hv k hk]
  exact h₂ k hk

/-! ### The straight-line form -/

/-- **The batched evaluations of one point set, straight-line form** (fewer than four commitments).

    Reading: for the plan's set number `s`, the block writes one word for each rotation of the set,
    `Σ_i x1^i · e_i` over the commitments `i` of the set, after the words of the sets before it. It
    reads only the powers and the evaluations and writes them last, so it needs no fact on where the
    window is. -/
theorem evalSet_unrolled_refines {Pc : Precompiles} (C : Ctx) (env : ExecEnv) (p : Plan)
    (hs : OpenShape p) (s : ℕ) (S : PointSet) (T : OpeningSet) (hS : p.sets[s]? = some S)
    (hT : p.opening.sets[s]? = some T) (hr : T.rolled = false) :
    RefinesIn (evalSetW p s T) (RepEvalsIn p) (RepSetEval p s)
      (fun a : Reads (Fr r) G × Quot (Fr r) => some (setEvalT p a.1 a.2 S))
      (semL C env (Oracle.ordinary Pc) (evalSetC p s T)) := by
  obtain rfl := schedSet_eq hS hT
  have hm : S ∈ p.sets := List.mem_of_getElem? hS
  obtain ⟨hn, hM⟩ := set_nonempty hs hm
  refine refinesIn_own (f := fun a : Reads (Fr r) G × Quot (Fr r) => setEvalT p a.1 a.2 S)
    fun ⟨rd, q⟩ V σ hV ⟨hx, hE⟩ => ?_
  -- the first polynomial, the others one by one, the stores
  obtain ⟨A₁, r₁, s₁⟩ := seed_runs (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V) hm hE hM
    []
  replace r₁ : semL C env (Oracle.ordinary Pc) (toACodeL (p.opening.seedPC (schedSet p S))) V σ =
    .next (A₁ ++ V) σ := r₁
  have hrow : ∀ i < S.coms.length - 1, ∀ A, Sums S.rots.length (partT p rd q S (i + 1)) [] A →
      ∃ A', Runs C env (Oracle.ordinary Pc) V σ ((List.range S.rots.length).map fun k =>
        OpeningSchedule.addEvalPC k (p.opening.evalLd (evalRef p.addresses p.protocol
          (S.coms.getD (i + 1) none) (S.rots.getD k 0))) (p.opening.winLd .x1Powers (i + 1))) A A' ∧
        Sums S.rots.length (partT p rd q S (i + 1 + 1)) [] A' := fun i hi A hA => by
    have hc := coms_le_x1Count hm
    obtain ⟨A', h₁, h₂, -⟩ := addRow (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V)
      (σ := σ) S.rots.length (fun k => p.opening.evalLd (evalRef p.addresses p.protocol
        (S.coms.getD (i + 1) none) (S.rots.getD k 0))) (p.opening.winLd .x1Powers (i + 1)) _
      (A₀ := []) (evT p rd q S (i + 1)) (powT (cutT p) rd.x1 (i + 1))
      (fun A' hg => (hg.look V (by decide)).trans hV.2)
      (fun k hk A' _ => evT_at hm hE (by omega) hk) (fun A' _ => winLd_pow hx _ (by omega)) hA
    exact ⟨A', h₁, fun k hk => by rw [partT_succ]; exact h₂.1 k hk, h₂.2⟩
  obtain ⟨A₂, r₂, s₂⟩ := runs_up (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V) (σ := σ) _
    (fun i A => Sums S.rots.length (partT p rd q S (i + 1)) [] A) (S.coms.length - 1) hrow A₁ s₁
  rw [show S.coms.length - 1 + 1 = S.coms.length by omega] at s₂
  obtain ⟨τ, h₃, h₄, h₅⟩ := persist_sem (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V)
    (σ := σ) (s := s) s₂.1
  refine ⟨A₂, τ, ?_, h₄, fun k hk => h₅ k fun h => hk (.inl h)⟩
  unfold OpeningSchedule.evalSetPC OpeningSchedule.unrolledPC
  rw [hr, ite_eq_right (by decide), toACodeL_append, toACodeL_append, toACodeL_withPre,
    List.append_assoc, semL_append_next _ r₁, schedSet_rows (fun i e k =>
      OpeningSchedule.addEvalPC k (p.opening.evalLd e) (p.opening.winLd .x1Powers i)),
    semL_append_next _ r₂, h₃]

end

end Midfall.Proofs.Algebra.Stages
