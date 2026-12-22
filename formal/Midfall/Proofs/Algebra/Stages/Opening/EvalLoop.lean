import Midfall.Proofs.Algebra.Stages.Opening.EvalRow

/-!
# Midfall.Proofs.Algebra.Stages.Opening.EvalLoop: the batched evaluations of a set, loop form

## Purpose
The same function as in EvalRow.lean, for the form that is printed from four polynomials on: a table
of the addresses of the evaluations, then a loop over the polynomials that loads each evaluation
through the table. Layer: algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `rollBody`: the body of the loop. `RollInv`: **its invariant.**

## Main statements
* `tab_getD`: entry `i·n + k` of the table is the address of polynomial `i` at rotation number `k`.
* `evalTab_ne_data`: the region of a table is not `data`.
* `roll_iter`: **one iteration adds one polynomial to every sum.**
* `evalSet_rolled_refines`: **the loop form computes `setEvalT`.**

## Proof strategy
`forIter_inv`. Before iteration `j` the sums are `partT … (j+1)`, and the block has the same names
as at the start; the values of the counter and of the two cursors are not described. They need not
be: the meaning of a load is the word of the slot in its annotation, and the annotation of the load
through the table is the slot of `tab_getD`.

## Assumptions
`OpenShape.wf`.

## Not covered
**That the table really has these addresses, and that the cursors point at the annotated slots.**
That is the business of the certified check of the memory map, not of this statement.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1053-1127`; deployed contract lines 2837–3018;
`Midfall/Ir/Blocks/Opening/EvalSets.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet comRef evalRef)

/-! ### Lists and names -/

/-- Entry `i · n + k` of a concatenation of pieces of length `n` is entry `k` of piece `i`. -/
theorem flatMap_getElem? {α β : Type} (f : α → List β) (n : ℕ) : ∀ (l : List α),
    (∀ a ∈ l, (f a).length = n) → ∀ i (hi : i < l.length), ∀ k < n,
      (l.flatMap f)[i * n + k]? = (f l[i])[k]?
  | a :: l, h, 0, _, k, hk => by
      have ha : (f a).length = n := h a (by simp)
      simp [List.getElem?_append_left (show k < (f a).length by omega)]
  | a :: l, h, i + 1, hi, k, hk => by
      have ha : (f a).length = n := h a (by simp)
      have ih := flatMap_getElem? f n l (fun b hb => h b (by simp [hb])) i (by simpa using hi) k hk
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [ha, Nat.succ_mul]; omega), ha,
        show (i + 1) * n + k - n = i * n + k by rw [Nat.succ_mul]; omega, ih,
        List.getElem_cons_succ]

/-- Whether a name is bound depends on the names only. -/
theorem look_names : ∀ {A B : Vars}, A.map Prod.fst = B.map Prod.fst → ∀ y,
    (look A y = none ↔ look B y = none)
  | [], [], _, _ => Iff.rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: A, b :: B, h, y => by
      obtain ⟨h₁, h₂⟩ : a.1 = b.1 ∧ A.map Prod.fst = B.map Prod.fst := by simpa using h
      rw [look_cons, look_cons, h₁]
      split
      · simp
      · exact look_names h₂ y

/-- Variables whose first name is `x` and whose other names are those of `B`: a value of `x`, then
    variables with the names of `B`. -/
theorem names_cons {A B : Vars} {x : String} (h : A.map Prod.fst = x :: B.map Prod.fst) :
    ∃ w A', A = (x, w) :: A' ∧ A'.map Prod.fst = B.map Prod.fst := by
  cases A with
  | nil => simp at h
  | cons a A' =>
      obtain ⟨h₁, h₂⟩ : a.1 = x ∧ A'.map Prod.fst = B.map Prod.fst := by simpa using h
      exact ⟨a.2, A', by rw [← h₁], h₂⟩

section
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store}

/-- `x := e` for one of the block's own variables, for any word. -/
theorem runs_assignW {A : Vars} {x : String} (e : PExpr) (hx : look A x ≠ none) :
    ∃ w, Runs C env ω V σ [.assign x e] A (vset A x w) :=
  ⟨e.toAExpr.eval env (A ++ V) σ, by
    simp only [Runs, toACodeL, PCode.toACode, semL, ACode.sem, vset_own V _ hx]⟩

/-! ### The table -/

/-- **An entry of the table is the address of the evaluation**: entry `i · n + k` is that of
    polynomial `i` at rotation number `k`. -/
theorem tab_getD (p : Plan) (S : PointSet) {i k : ℕ} (hi : i < S.coms.length)
    (hk : k < S.rots.length) :
    (p.opening.tab (schedSet p S)).getD (i * S.rots.length + k) 0 =
      p.opening.evalAt (evalRef p.addresses p.protocol (S.coms.getD i none) (S.rots.getD k 0)) := by
  have hl : (schedSet p S).coms.length = S.coms.length := by simp [schedSet]
  have h := flatMap_getElem? OpenedCom.evals S.rots.length (schedSet p S).coms
    (fun c hc => by
      obtain ⟨c', -, rfl⟩ := List.mem_map.mp (show c ∈ S.coms.map _ from hc)
      simp) i (by omega) k hk
  unfold OpeningSchedule.tab OpeningSet.refs
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h, getD_lt _ _ hi, getD_lt _ _ hk]
  simp [schedSet, hk]

/-- The region of a table is not `data`. -/
theorem evalTab_ne_data (s : ℕ) : evalTab s ≠ "data" := by
  have h := idxName_ne (b := "ptr") (s := "data") (by decide) s
  exact h

/-! ### The loop -/

/-- The body of the loop of the set `S` at iteration `i`, which treats polynomial `i + 1`. -/
def rollBody (p : Plan) (S : PointSet) (i : ℕ) : List PCode :=
  [.letE "pow" (.load (pv "pow_p") "data" (p.opening.ix .x1Powers + (i + 1)))] ++
    ((List.range S.rots.length).map fun k => OpeningSchedule.addEvalPC k
      (.load (.rom .word (if k = 0 then pv "eval_p" else padd (pv "eval_p") (pm (32 * k)))
          ((p.opening.tab (schedSet p S)).getD ((i + 1) * S.rots.length + k) 0)) "data"
        (dataIx p.opening.challengeMptr
          ((p.opening.tab (schedSet p S)).getD ((i + 1) * S.rots.length + k) 0))) (pv "pow")) ++
    [.assign "pow_p" (padd (pv "pow_p") (pm 32)),
      .assign "eval_p" (padd (pv "eval_p") (pm (32 * S.rots.length)))]

variable {p : Plan} {rd : Reads (Fr r) G} {q : Quot (Fr r)} {S : PointSet}

/-- **The loop's state before iteration `j`**: the sums are over the first `j + 1` polynomials, and
    the block has the same variables as at the start, `B`. The cursors have some values: no
    annotated address depends on them. -/
def RollInv (p : Plan) (rd : Reads (Fr r) G) (q : Quot (Fr r)) (S : PointSet) (V : Vars) (σ : Store)
    (B : Vars) (j : ℕ) (V' : Vars) (τ : Store) : Prop :=
  τ = σ ∧ ∃ A, V' = A ++ V ∧ A.map Prod.fst = B.map Prod.fst ∧
    ∀ k < S.rots.length, Holds A (OpeningSchedule.qName k) (partT p rd q S (j + 1) k)

/-- **One iteration** adds one polynomial to every sum. -/
theorem roll_iter (hS : S ∈ p.sets) (hx : RepX1 p rd.x1 σ) (hE : EvalsAt p rd q σ)
    (hr : look V "r" = some rW) {B : Vars} (hBr : look B "r" = none) (hBi : look B "i" ≠ none)
    (hBp : look B "pow_p" ≠ none) (hBe : look B "eval_p" ≠ none) {j : ℕ}
    (hj : j + 1 < S.coms.length) (V' : Vars) (τ : Store) (h : RollInv p rd q S V σ B j V' τ) :
    ∃ V'' τ', iterStep (fun i W τ => blockRes W (semL C env ω (toACodeL (rollBody p S i)) W τ))
        (fun _ W τ => blockRes W (semL C env ω (toACodeL [.assign "i" (padd (pv "i") (pd 1))]) W τ))
        j V' τ = .next V'' τ' ∧ RollInv p rd q S V σ B (j + 1) V'' τ' := by
  obtain ⟨rfl, A, rfl, hN, hA⟩ := h
  have hc := coms_le_x1Count hS
  have hlen : A.length = B.length := by simpa using congrArg List.length hN
  -- `let pow`
  set A₁ : Vars := ("pow", wd (powT (cutT p) rd.x1 (j + 1))) :: A with hA₁
  have r₁ : Runs C env ω V τ [.letE "pow" (.load (pv "pow_p") "data"
      (p.opening.ix .x1Powers + (j + 1)))] A A₁ := Runs.let (hx (j + 1) (by omega))
  have g₁ : Grows (· = "pow") A A₁ := grows_let A "pow" _
  have hA₁r : look A₁ "r" = none := by
    rw [hA₁, look_cons, ite_eq_right (by decide)]; exact (look_names hN "r").mpr hBr
  -- the sums
  obtain ⟨A₂, r₂, s₂, n₂⟩ := addRow (C := C) (env := env) (ω := ω) (V := V) (σ := τ) S.rots.length
    (fun k => .load (.rom .word (if k = 0 then pv "eval_p" else padd (pv "eval_p") (pm (32 * k)))
        ((p.opening.tab (schedSet p S)).getD ((j + 1) * S.rots.length + k) 0)) "data"
      (dataIx p.opening.challengeMptr
        ((p.opening.tab (schedSet p S)).getD ((j + 1) * S.rots.length + k) 0))) (pv "pow")
    (partT p rd q S (j + 1)) (evT p rd q S (j + 1)) (powT (cutT p) rd.x1 (j + 1)) (A₀ := A₁)
    (A := A₁) (fun A' hg => by rw [hg.look V (by decide), look_append, hA₁r]; exact hr)
    (fun k hk A' _ => by
      have := evT_at hS hE hj hk
      rw [← tab_getD p S hj hk] at this
      exact this)
    (fun A' hg => .var ((Holds.keep (.new ..) hg (by decide)).own V))
    ⟨fun k hk => (hA k hk).keep g₁ (idxName_ne (s := "pow") (by decide) k), .refl _ _⟩
  -- the two cursors
  have bound : ∀ {A' : Vars} {y : String}, A'.map Prod.fst = A₁.map Prod.fst → y ≠ "pow" →
      look B y ≠ none → look A' y ≠ none := fun hA' hy hB h => hB ((look_names hN _).mp (by
    have := (look_names hA' _).mp h
    rwa [hA₁, look_cons, ite_eq_right (Ne.symm hy)] at this))
  obtain ⟨w₃, r₃⟩ := runs_assignW (C := C) (env := env) (ω := ω) (V := V) (σ := τ) (A := A₂)
    (x := "pow_p") (padd (pv "pow_p") (pm 32)) (bound n₂ (by decide) hBp)
  have n₃ := (vset_names A₂ "pow_p" w₃).trans n₂
  obtain ⟨w₄, r₄⟩ := runs_assignW (C := C) (env := env) (ω := ω) (V := V) (σ := τ)
    (A := vset A₂ "pow_p" w₃) (x := "eval_p") (padd (pv "eval_p") (pm (32 * S.rots.length)))
    (bound n₃ (by decide) hBe)
  have n₄ := (vset_names (vset A₂ "pow_p" w₃) "eval_p" w₄).trans n₃
  -- leaving the body drops `pow`
  obtain ⟨w₅, A₅, e₅, n₅⟩ := names_cons (B := A) (n₄.trans (by rw [hA₁, List.map_cons]))
  have l₅ : A₅.length = A.length := by simpa using congrArg List.length n₅
  have hq : ∀ k < S.rots.length, Holds A₅ (OpeningSchedule.qName k) (partT p rd q S (j + 2) k) := by
    intro k hk
    have h := ((s₂.1 k hk).keep (grows_assign A₂ "pow_p" w₃) (idxName_ne (by decide) k)).keep
      (grows_assign _ "eval_p" w₄) (idxName_ne (by decide) k)
    rw [e₅, Holds, look_cons, ite_eq_right
      (Ne.symm (idxName_ne (s := "pow") (by decide) k))] at h
    rw [Holds, h, partT_succ]
  have hbody : semL C env ω (toACodeL (rollBody p S j)) (A ++ V) τ =
      .next ((("pow", w₅) :: A₅) ++ V) τ := by
    rw [← e₅]; exact ((r₁.append r₂).append (r₃.append r₄))
  -- the counter
  obtain ⟨w₆, r₆⟩ := runs_assignW (C := C) (env := env) (ω := ω) (V := V) (σ := τ) (A := A₅)
    (x := "i") (padd (pv "i") (pd 1)) (fun h => hBi ((look_names (n₅.trans hN) _).mp h))
  have r₆' : semL C env ω (toACodeL [.assign "i" (padd (pv "i") (pd 1))]) (A₅ ++ V) τ =
    .next (vset A₅ "i" w₆ ++ V) τ := r₆
  refine ⟨vset A₅ "i" w₆ ++ V, τ, ?_, rfl, _, rfl, ((vset_names _ _ _).trans n₅).trans hN,
    fun k hk => (hq k hk).keep (grows_assign _ _ _) (idxName_ne (by decide) k)⟩
  rw [iterStep, hbody, blockRes_next, List.cons_append,
    restoreV_cons _ _ _ (by simp [l₅])]
  dsimp only
  rw [r₆', blockRes_next, restoreV_same _ _ (by simp [vset_length])]

/-! ### The sub-block -/

/-- The variables of the block after the start of the sums and the three `let`s of the loop. -/
theorem roll_start {n : ℕ} {a : ℕ → Fr r} {A : Vars} (h : Sums n a [] A) (w₁ w₂ w₃ : U256) :
    let B : Vars := ("i", w₁) :: ("eval_p", w₂) :: ("pow_p", w₃) :: A
    look B "r" = none ∧ look B "i" ≠ none ∧ look B "pow_p" ≠ none ∧ look B "eval_p" ≠ none ∧
      ∀ k < n, Holds B (OpeningSchedule.qName k) (a k) := by
  refine ⟨?_, by simp [look_cons], by simp [look_cons], by simp [look_cons], fun k hk => ?_⟩
  · simp only [look_cons, String.reduceEq, ite_false]
    exact h.2 "r" (by decide)
  · simp only [Holds, look_cons, Ne.symm (idxName_ne (b := "q_eval_set_") (s := "i") (by decide) k),
      Ne.symm (idxName_ne (b := "q_eval_set_") (s := "eval_p") (by decide) k),
      Ne.symm (idxName_ne (b := "q_eval_set_") (s := "pow_p") (by decide) k), ite_false]
    exact h.1 k hk

/-- **The batched evaluations of one point set, loop form** (four commitments or more). The block
    also writes its table of addresses, in the region `ptr s`.

    Reading: the statement of `evalSet_unrolled_refines`, for the other printed form.

    The value of a table entry does not matter to the meaning: the outer load is annotated with the
    slot it reads (`viaTab`). That the table really has these addresses is the business of the
    check, which allows eight tables (`MainMap.table`).

    Strategy: the table is stored in its own region, so the powers and the evaluations are still
    there; then the start of the sums as in the other form, the loop (`roll_iter`), the stores. -/
theorem evalSet_rolled_refines {Pc : Precompiles} (C : Ctx) (env : ExecEnv) (p : Plan)
    (hs : OpenShape p) (s : ℕ) (S : PointSet) (T : OpeningSet) (hS : p.sets[s]? = some S)
    (hT : p.opening.sets[s]? = some T) (hr : T.rolled = true) :
    RefinesIn (evalSetW p s T) (RepEvalsIn p) (RepSetEval p s)
      (fun a : Reads (Fr r) G × Quot (Fr r) => some (setEvalT p a.1 a.2 S))
      (semL C env (Oracle.ordinary Pc) (evalSetC p s T)) := by
  obtain rfl := schedSet_eq hS hT
  have hm : S ∈ p.sets := List.mem_of_getElem? hS
  obtain ⟨hn, hM⟩ := set_nonempty hs hm
  refine refinesIn_own (f := fun a : Reads (Fr r) G × Quot (Fr r) => setEvalT p a.1 a.2 S)
    fun ⟨rd, q⟩ V σ hV ⟨hx, hE⟩ => ?_
  -- the table: it is in another region, so the powers and the evaluations are still there
  obtain ⟨σ₁, e₁, -, f₁⟩ := stores_sem (C := C) (env := env) (ω := Oracle.ordinary Pc) (evalTab s) 0
    (schedSet p S).refs.length
    (fun j => p.opening.evalAdr ((schedSet p S).refs.getD j .linearization))
    (fun j => BitVec.ofNat 256 (p.opening.evalAt ((schedSet p S).refs.getD j .linearization))) V
    (fun j => .store (pm (p.opening.scratch + 32 * j)) (evalTab s) j
      (p.opening.evalAdr ((schedSet p S).refs.getD j .linearization)))
    (fun j => ⟨_, by rw [Nat.zero_add]; rfl⟩)
    (fun j _ τ => by cases (schedSet p S).refs.getD j .linearization <;> rfl) σ
  have hd : ∀ j, σ₁ (.mem "data" j) = σ (.mem "data" j) := fun j =>
    f₁ _ fun k _ h => evalTab_ne_data s (Slot.mem.inj h).1.symm
  have hx₁ : RepX1 p rd.x1 σ₁ := fun i hi => (hd _).trans (hx i hi)
  have hE₁ : EvalsAt p rd q σ₁ := fun S hS c hc rot hrot => (hd _).trans (hE S hS c hc rot hrot)
  -- the first polynomial
  obtain ⟨A₁, r₁, s₁⟩ := seed_runs (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V) hm hE₁
    hM []
  replace r₁ : semL C env (Oracle.ordinary Pc) (toACodeL (p.opening.seedPC (schedSet p S))) V σ₁ =
    .next (A₁ ++ V) σ₁ := r₁
  -- the loop
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := roll_start s₁ (BitVec.ofNat 256 1)
    (Op2.eval .add (BitVec.ofNat 256 p.opening.scratch) (BitVec.ofNat 256 (32 * S.rots.length)))
    (Op2.eval .add (BitVec.ofNat 256 (p.opening.at' .x1Powers)) (BitVec.ofNat 256 (32 * 1)))
  obtain ⟨V₂, τ₂, e₂, hτ, A₂, rfl, n₂, s₂⟩ := forIter_inv _ (RollInv p rd q S V σ₁ _)
    (S.coms.length - 1) 0 (fun j _ hj V' τ h => roll_iter (C := C) (env := env)
      (ω := Oracle.ordinary Pc) hm hx₁ hE₁ hV.2 b₁ b₂ b₃ b₄ (by omega) V' τ h)
    (_ ++ V) σ₁ ⟨rfl, _, rfl, rfl, b₅⟩
  rw [hτ] at e₂
  rw [show 0 + (S.coms.length - 1) + 1 = S.coms.length by omega] at s₂
  obtain ⟨w₃, A₃, rfl, n₃⟩ := names_cons (B := ("eval_p", _) :: ("pow_p", _) :: A₁) n₂
  -- the stores
  obtain ⟨τ, h₃, h₄, h₅⟩ := persist_sem (C := C) (env := env) (ω := Oracle.ordinary Pc) (V := V)
    (σ := σ₁) (s := s) (A := A₃) (p := p) (rd := rd) (q := q) (S := S) (fun k hk => by
      have h := s₂ k hk
      rwa [Holds, look_cons, ite_eq_right (Ne.symm (idxName_ne (by decide) k))] at h)
  refine ⟨A₃, τ, ?_, h₄, fun k hk => (h₅ k fun h => hk (.inl h)).trans
    (f₁ k fun j hj h => hk (.inr ⟨hr, j, hj, h⟩))⟩
  have l₃ : (A₃ ++ V).length = (A₁ ++ V).length + 2 := by
    have := congrArg List.length n₃
    simp only [List.length_map, List.length_cons] at this
    simp [this]; omega
  have e₃ : semL C env (Oracle.ordinary Pc) (toACodeL
      [.letE "pow_p" (p.opening.winA .x1Powers 1),
       .letE "eval_p" (padd (pm p.opening.scratch) (pm (32 * S.rots.length))),
       .forN (S.coms.length - 1) [.letE "i" (pd 1)] (.op2 .lt (pv "i") (pm S.coms.length))
         (fun _ => [.assign "i" (padd (pv "i") (pd 1))]) (rollBody p S) .line]) (A₁ ++ V) σ₁ =
      .next (A₃ ++ V) σ₁ := by
    simp only [toACodeL, PCode.toACode, PExpr.toAExpr, OpeningSchedule.winA, OpeningSchedule.adr,
      semL, ACode.sem, AExpr.eval, List.cons_append] at e₂ ⊢
    rw [e₂, blockRes_next, restoreV_cons _ _ _ (by simp [l₃])]
  have hl : (schedSet p S).coms.length = S.coms.length := by simp [schedSet]
  unfold OpeningSchedule.evalSetPC OpeningSchedule.rolledPC OpeningSchedule.stagePC
  rw [hr, ite_eq_left rfl]
  dsimp only
  rw [toACodeL_append, toACodeL_append, toACodeL_append, toACodeL_withPre,
    zipIdx_map_range _ .linearization, List.append_assoc, List.append_assoc,
    semL_append_next _ e₁, semL_append_next _ r₁, hl]
  exact (semL_append_next _ e₃).trans h₃

end

end Midfall.Proofs.Algebra.Stages
