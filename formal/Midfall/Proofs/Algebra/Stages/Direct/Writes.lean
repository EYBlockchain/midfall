import Midfall.Gen.Plan.Direct.Parts
import Midfall.Proofs.Algebra.Stages.Garbage.QuotientWrites
import Midfall.Proofs.QuotientPart

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Writes: what the direct quotient writes in `data`

## Purpose
The proof of `garbage` needs that the quotient's block has no `return` and does not write over a
point of the proof. The points are in the region `data`; the block writes one word of it, its
result. This file reads both facts off the code. Layer: algebra (SPEC §10), part 1, group W0 of
docs/STAGES.md.

## Main definitions
None.

## Main statements
* `gen_only`: the lines of an expression write nothing in `data`. `identity_only`: nor does the
  function of an identity.
* `section_only`: **the block writes one word of `data`, its result**, if the functions of the
  arguments write none.
* `direct_quotOk`: **the same for a plan**, in the words that `garbage` uses (`QuotOk`).

## Proof strategy
One lemma for each builder, computed by `only_in`, for any set `S` of words: a builder whose stores
are all to `msm`, `numer`, `sel` or `spow` has the property for every `S`. A call counts with the
body of the function; for the arguments' functions this is `families_only`. The one store to `data`
is `resultPC`.

## Assumptions
None.

## Not covered
Which other regions are written: `directW` (`Section.lean`), for a run.

## References
`Midfall/Proofs/Algebra/Stages/Garbage/QuotientWrites.lean` (the interpreter's block, and the
arguments' bodies); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open Midfall.Ir.Qvm hiding copyRunPC
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Proofs

section
variable {p : ℕ} (D : Placed p) {S : ℕ → Prop}

/-! ### The helpers -/

/-- The lines of a sum. -/
theorem dot_only (ts : List (PExpr × PExpr)) : Only S (dotPC ts) := by
  simp only [dotPC]; only_in

/-- `sum_exprs`. -/
theorem sumBody_only (cs : List (Fr p)) (at' : Nat → RegionName × Nat) :
    Only S (sumBody D cs at') := by
  have := dot_only (S := S)
  simp only [sumBody, barrierPC, loadR]; only_in

/-- `sum_exprs_by_degree`. -/
theorem degreeBody_only (cs : List (Fr p)) (at' : Nat → Nat) : Only S (degreeBody D cs at') := by
  have := dot_only (S := S)
  simp only [degreeBody, barrierPC, loadR]; only_in

/-- `pair_wise_prod_by_degree` writes in the region `msm`. -/
theorem productBody_only (nx ny : Nat) (ts : Nat → Nat) (xs ys : Nat → RegionName × Nat) :
    Only S (productBody D nx ny ts xs ys) := by
  have := dot_only (S := S)
  simp only [productBody, barrierPC, loadR]; only_in

/-! ### The functions of the identities -/

/-- The helpers that an expression calls. -/
theorem callOf_only (g : Nat) : ∀ {e : DExpr (Fr p)}, ∀ h ∈ callOf D g e, Only S h.inst
  | .const _, _, hm | .one, _, hm | .read _, _, hm => by simp [callOf] at hm
  | .neg a, h, hm => callOf_only g (e := a) h hm
  | .add a b, h, hm | .mul a b, h, hm =>
      (List.mem_append.1 hm).elim (callOf_only g h) (callOf_only g h)
  | .sum .., h, hm => by obtain rfl := List.mem_singleton.1 hm; exact sumBody_only D _ _
  | .pairs .., h, hm => by obtain rfl := List.mem_singleton.1 hm; exact degreeBody_only D _ _

/-- One line of an expression. -/
theorem lineOf_only {calls : List HelperCall} (h : ∀ c ∈ calls, Only S c.inst) (k d : Nat)
    (e : PExpr) (s : String) : Only S (lineOf k e s calls d).1 := by
  cases calls with
  | nil => simp only [lineOf]; split <;> only_in
  | cons c cs =>
      have := h c (List.mem_cons_self ..)
      simp only [lineOf]; only_in

/-- A sum or a product of two expressions. -/
theorem binary_only {g : Nat} {o : Op3} {sgn : String} {a b : DExpr (Fr p)} {la lb : Nat → Lines}
    (h1 : ∀ k d, Only S (la k d).1) (h2 : ∀ k d, Only S (lb k d).1) (k d : Nat) :
    Only S (binary D g o sgn a b la lb k d).1 := by
  have line : ∀ (e : DExpr (Fr p)) k d x s, Only S (lineOf k x s (callOf D g e) d).1 :=
    fun e k d x s => lineOf_only (fun c hc => callOf_only D g c hc) k d x s
  unfold binary
  dsimp only
  split
  · exact (only_append _ _).2 ⟨h1 _ _, line _ _ _ _ _⟩
  · split
    · exact (only_append _ _).2 ⟨h2 _ _, line _ _ _ _ _⟩
    · exact (only_append _ _).2 ⟨(only_append _ _).2 ⟨h1 _ _, h2 _ _⟩,
        lineOf_only (by simp) _ _ _ _⟩

/-- **The lines of an expression write nothing in `data`.** -/
theorem gen_only (g : Nat) : ∀ (e : DExpr (Fr p)) (k d : Nat), Only S (gen D g e k d).1
  | e, k, d => by
      -- Strategy: along the generator; each case is a list of lines of parts and one more line.
      rw [gen.eq_def]
      split
      · exact lineOf_only (fun c hc => callOf_only D g c hc) _ _ _ _
      · split
        · exact (only_append _ _).2 ⟨gen_only g _ _ _, lineOf_only (by simp) _ _ _ _⟩
        · split
          · exact binary_only D (gen_only g _) (fun _ _ => only_nil) _ _
          · exact (only_append _ _).2 ⟨(only_append _ _).2 ⟨gen_only g _ _ _, gen_only g _ _ _⟩,
              lineOf_only (by simp) _ _ _ _⟩
        · exact binary_only D (gen_only g _) (gen_only g _) _ _
        · exact binary_only D (gen_only g _) (gen_only g _) _ _
        · exact only_nil
termination_by e => sizeOf e

/-- **The function of an identity writes nothing in `data`**: its sum is in `numer` or `sel`. -/
theorem identity_only (j : Nat) (g : GateFn (Fr p)) : Only S (identityPF D j g).body := by
  have := gen_only (S := S) D g.gate g.expr.strip 0 0
  simp only [identityPF, identityBody, leavePC, foldPC']
  cases g.target <;> only_in

/-! ### The section -/

/-- A call of a function. -/
theorem callPC_only {f : PFn} (h : Only S f.body) : OnlyIn S (callPC f).toACode := by
  simp only [callPC]; only_in

/-- What a gate needs is written in `msm`. -/
theorem before_only (g : Nat) : Only S (beforeGate D g) := by
  have := productBody_only (S := S) D
  simp only [beforeGate, only_append, only_map]
  refine ⟨fun v _ => ?_, fun t _ => ?_⟩
  · simp only [shiftPC, wordLoop]; only_in
  · simp only [tablePC]; only_in

/-- The calls of the gates' identities. -/
theorem gates_only : ∀ (last : Option Nat) (gs : List (GateFn (Fr p) × Nat)),
    Only S (gatesPC D last gs)
  | _, [] => only_nil
  | last, (g, j) :: gs => by
      have h1 := callPC_only (identity_only (S := S) D j g)
      have h2 := before_only (S := S) D g.gate
      have h3 := gates_only (some g.gate) gs
      simp only [gatesPC, only_append, only_ite, only_prePC, only_cons]
      exact ⟨⟨fun _ => ⟨h1, only_nil⟩, fun _ => ⟨h2, h1, only_nil⟩⟩, h3⟩

/-- The copies are written in `msm`. -/
theorem copies_only : Only S (copiesPC D) := by
  simp only [copiesPC, only_prePC, only_flatMap, copyPC, only_map]
  intro v _ n _
  simp only [copyRunPC]
  split <;> only_in

/-- The zeroes are written in `sel` and `numer`. -/
theorem zero_only : OnlyIn S (zeroPC D).toACode := by
  simp only [zeroPC, wordLoop]
  split
  · only_in
  · simp only [PCode.toACode, OnlyIn, toACodeL_only]
    refine ⟨by only_in, fun j _ => ?_, by only_in⟩
    split <;> only_in

/-- **The block writes one word of `data`, the one with its result**, if the calls of the
    arguments' functions write none. -/
theorem section_only {fams : List PFn} (h : ∀ f ∈ fams, OnlyIn S (callPC f).toACode)
    (hS : S (dataIx D.A.dataBase D.A.quotEval)) : OnlyIn S (sectionPC D fams).toACode := by
  have h1 := zero_only (S := S) D
  have h2 := copies_only (S := S) D
  have h3 := gates_only (S := S) D
  have h4 : Only S (fams.map callPC) := (only_map _ _).2 h
  simp only [sectionPC, powersPC, resultPC, loadR]
  only_in

end

end Midfall.Proofs.Algebra.Stages.Direct

namespace Midfall.Proofs.Algebra.Stages
open Midfall.Ir Midfall.Gen Midfall.Proofs

/-- **The direct quotient has no `return` and names one word of `data` as written**,
    `QUOTIENT_EVAL_MPTR`. So a run of the contract can be cut after the block, and the block does
    not write over a point of the proof. The same predicate `QuotOk` holds of the interpreter's
    block (`quotOk_of_parts`).

    It holds for every plan `p` and all steps `d`, whether the planner made them or not. -/
theorem direct_quotOk (p : Plan) (d : DirectPlan) : QuotOk p (blockOf p d).section := by
  have h : OnlyInL (fun i => i = slotIx p .quotientEval)
      (toACodeL [(blockOf p d).section.code]) :=
    (toACodeL_only _).2 ((only_cons _ _).2
      ⟨Direct.section_only (p.placed d) (families_only _ _ _ _) rfl, only_nil⟩)
  exact ⟨h.retFree, fun _ => h.writes⟩

end Midfall.Proofs.Algebra.Stages
