import Midfall.Proofs.Algebra.Stages.QuotientFamilies

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupRules: rules for the lines of a body

## Purpose
Short rules to run the lines of a generated body one after the other: the value of the three shapes
of expressions, a declaration, a store, a loop with one counter, and a block that computes a value
and folds it into the main accumulator. Layer: algebra (SPEC §10).

## Main definitions
The tactic `lksem` runs a few lines by computation.

## Main statements
* `val_mul`, `val_add`, `val_sub`: the value of `mulmod(a, b, r)`, `addmod(a, b, r)` and
  `addmod(a, sub(r, b), r)` on canonical words; `val_var`, `val_one`, `val_zero`: of a variable and
  of two literals.
* `semL_step`, `semL_let`, `semL_store`: one line, then the others.
* `foldBlock_adds`: **a block that computes a value and folds it adds one identity.**
* `forN_inv`: **a loop, by an invariant.**

## Proof strategy
Each rule unfolds the meaning once, so that the proofs about the bodies do not. The loop's rule is
`forIter_inv` with the counter in front of the variables: the counter's value stays unknown, because
the meaning takes the number of iterations and all slots from the annotations.

## Assumptions
None.

## Not covered
That the counter has the value that the annotations suppose, and that the printed condition stops
the loop after this number of iterations: the coverage proofs, `Midfall/Proofs/Coverage`.

## References
`Midfall/Proofs/Algebra/Rules.lean`, `Stages/QuotientRel.lean` (`mainFold_adds`); SPEC §10.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### Lines -/

/-- Computing the meaning of a few lines: unfold the code, read the variables. -/
scoped macro "lksem" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
    blockRes, restoreV, wd_mul, wd_add, $ts,*])

/-! ### Expressions

The bodies compute with three shapes of expressions on canonical words. Each rule gives the value of
one shape from the values of its parts. -/

section Eval
variable {env : ExecEnv} {V : Vars} {σ : Store} {a b : PExpr} {x y : Fr r}

/-- A variable. -/
theorem val_var {n : String} {v : U256} (h : look V n = some v) :
    (pv n).toAExpr.eval env V σ = v := by simp [PExpr.toAExpr, AExpr.eval, h]

/-- The literal 1. -/
theorem val_one : (pd 1).toAExpr.eval env V σ = wd (1 : Fr r) := by
  rw [wd, ZMod.val_one]; rfl

/-- The literal 0. -/
theorem val_zero : (pd 0).toAExpr.eval env V σ = wd (0 : Fr r) := by
  rw [wd, ZMod.val_zero]; rfl

/-- A product. -/
theorem val_mul (hr : look V "r" = some rW) (ha : a.toAExpr.eval env V σ = wd x)
    (hb : b.toAExpr.eval env V σ = wd y) :
    (pmulmod a b (pv "r")).toAExpr.eval env V σ = wd (x * y) := by
  simp [PExpr.toAExpr, AExpr.eval, ha, hb, hr, wd_mul]

/-- A sum. -/
theorem val_add (hr : look V "r" = some rW) (ha : a.toAExpr.eval env V σ = wd x)
    (hb : b.toAExpr.eval env V σ = wd y) :
    (PExpr.op3 .addmod a b (pv "r")).toAExpr.eval env V σ = wd (x + y) := by
  simp [PExpr.toAExpr, AExpr.eval, ha, hb, hr, wd_add]

/-- A difference, as the bodies print it: `addmod(a, sub(r, b), r)`. -/
theorem val_sub (hr : look V "r" = some rW) (ha : a.toAExpr.eval env V σ = wd x)
    (hb : b.toAExpr.eval env V σ = wd y) :
    (PExpr.op3 .addmod a (.op2 .sub (pv "r") b) (pv "r")).toAExpr.eval env V σ = wd (x - y) := by
  simp [PExpr.toAExpr, AExpr.eval, ha, hb, hr, wd_sub]

end Eval

section Lines
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {V V' : Vars} {σ σ' : Store}

/-- A statement, then more lines. -/
theorem semL_step {c : PCode} (cs : List PCode)
    (h : c.toACode.sem C env ω V σ = .next V' σ') :
    semL C env ω (toACodeL (c :: cs)) V σ = semL C env ω (toACodeL cs) V' σ' :=
  semL_cons_next _ h

/-- A declaration, then more lines. -/
theorem semL_let {x : String} {e : PExpr} {v : U256} (cs : List PCode)
    (h : e.toAExpr.eval env V σ = v) :
    semL C env ω (toACodeL (.letE x e :: cs)) V σ = semL C env ω (toACodeL cs) ((x, v) :: V) σ :=
  semL_step cs (by rw [← h]; rfl)

/-- A store, then more lines. -/
theorem semL_store {t e : PExpr} {q : RegionName} {i : Nat} {v : U256} (cs : List PCode)
    (h : e.toAExpr.eval env V σ = v) :
    semL C env ω (toACodeL (.store t q i e :: cs)) V σ =
      semL C env ω (toACodeL cs) V (σ.set (.mem q i) v) :=
  semL_step cs (by rw [← h]; rfl)

end Lines

/-! ### A block that ends with the fold -/

/-- **A block that computes a value and folds it.** If the lines `pre` end with the value `x` in the
    variable `v`, leave `r` and `y` readable, and change only the slots `W`, none of which is an
    accumulator, then the block adds the identity `x` and forgets its variables.

    `h` has two more hypotheses for the lines: the inputs are in the store, and the accumulators
    have the values `a`; the lines must leave the accumulators as they are.

    Used by `lkChunk_adds`, `lkEnds_adds` and `trashTerm_adds`. -/
theorem foldBlock_adds {cfg : QCfg} {W : Slot → Prop} {In : Store → Prop} {y x : Fr r} {V1 : Vars}
    (C : Ctx) (env : ExecEnv) (ω : Oracle) (P : NativePlan) (pre : List PCode) (v : String)
    (h : ∀ (a : Accs r) σ, In σ → AccRep cfg y a σ → ∃ A σ',
      semL C env ω (toACodeL pre) V1 σ = .next (A ++ V1) σ' ∧ look (A ++ V1) "r" = some rW ∧
        look (A ++ V1) "y" = some (wd y) ∧ look (A ++ V1) v = some (wd x) ∧ AccRep cfg y a σ' ∧
        ∀ k, ¬ W k → σ' k = σ k) :
    AddsBetween cfg (fun k => W k ∨ numerW k) In (fun _ => True) y (onMain [x]) (· = V1) (· = V1)
      (semL C env ω (toACodeL [.block (pre ++ foldPC P v)])) := by
  rintro a _ σ rfl hi ha
  obtain ⟨A, σ₁, e1, hr, hy, hv, a1, f1⟩ := h a σ hi ha
  obtain ⟨σ₂, e2, a2, f2⟩ := mainFold_adds C env ω P.toMainMap (e := pv v) (v := x) hr hy a1
    (fun w => by simp [PExpr.toAExpr, AExpr.eval, hv])
  refine ⟨_, σ₂, ?_, rfl, trivial, a2, fun k hk => ?_⟩
  · simp only [toACodeL, PCode.toACode]
    rw [semL_single, ACode.sem, toACodeL_append, semL_append_next _ e1]
    refine (congrArg (blockRes _) e2).trans ?_
    simp [blockRes, restoreV]
  · exact (f2 k fun h => hk (.inr h)).trans (f1 k fun h => hk (.inl h))

/-! ### Loops -/

section Loop
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **The meaning of a loop with one counter `i` of its own**, by an invariant.

    In words: let `I j` hold of the variables and the store before iteration `j`, for `j = 0` by
    `h0`. If every iteration leads from `I j` to `I (j + 1)`, then the loop ends normally in a state
    with `I n`, and the counter is gone.

    `hb` is asked for every value `c` of the counter: the meaning takes the number of iterations and
    every slot from the annotations, never from the counter. `hlen`: the invariant fixes the number
    of variables, so that the end of the loop forgets the counter and nothing else.

    Used by `products_run` (four loops) and `sharedPrefix_sem`. -/
theorem forN_inv (n : Nat) (i : String) (e0 cond : PExpr) (ep : PExpr) (body : Nat → List PCode)
    (tr : ForLayout) (I : Nat → Vars → Store → Prop) {V : Vars} {σ : Store} (h0 : I 0 V σ)
    (hlen : ∀ j V' σ', I j V' σ' → V'.length = V.length)
    (hb : ∀ j < n, ∀ c V' σ', I j V' σ' → ∃ V'' σ'',
      blockRes ((i, c) :: V') (semL C env ω (toACodeL (body j)) ((i, c) :: V') σ') =
        .next ((i, c) :: V'') σ'' ∧ I (j + 1) V'' σ'') :
    ∃ V' σ', (PCode.forN n [.letE i e0] cond (fun _ => [.assign i ep]) body tr).toACode.sem
      C env ω V σ = .next V' σ' ∧ I n V' σ' := by
  -- Strategy: `forIter_inv` with the counter in front.
  obtain ⟨V', σ', h1, c, V'', rfl, h2⟩ := forIter_inv
    (iterStep (fun j W τ => blockRes W (semL C env ω (toACodeL (body j)) W τ))
      (fun j W τ => blockRes W (semL C env ω (toACodeL [.assign i ep]) W τ)))
    (fun j W τ => ∃ c V', W = (i, c) :: V' ∧ I j V' τ) n 0 (by
      rintro j - hj W τ ⟨c, V', rfl, hI⟩
      obtain ⟨V'', σ'', h1, h2⟩ := hb j (by omega) c V' τ hI
      refine ⟨_, _, ?_, ⟨ep.toAExpr.eval env ((i, c) :: V'') σ'', V'', rfl, h2⟩⟩
      rw [iterStep, h1]
      simp [toACodeL, PCode.toACode, semL, ACode.sem, vset, blockRes, restoreV])
    ((i, e0.toAExpr.eval env V σ) :: V) σ ⟨_, V, rfl, h0⟩
  refine ⟨V'', σ', ?_, by simpa using h2⟩
  simp only [PCode.toACode, ACode.sem, toACodeL, semL] at h1 ⊢
  rw [h1]
  exact congrArg (Res.next · σ') (restoreV_cons V V'' _ (hlen _ _ _ h2))

end Loop

end Midfall.Proofs.Algebra.Stages
