import Midfall.Proofs.Coverage.Sections.Direct.Tree
import Midfall.Proofs.Quotient.Direct.Uses

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Reads: what the gates read is there

## Purpose
A gate identity reads evaluations, limbs of vectors, entries of tables, coefficient lists and
constants, and it calls helpers. This file proves that all of it is there when the areas that the
gate uses are written. Layer: coverage (SPEC §3, §11).

## Main definitions
* `Sound D`: what is known of the program and its addresses: the program is one that the planner
  makes, and every evaluation that it reads is a word of `data`.
* `HelpersIn C D`: the functions of the gates are in the table of functions.
* `Written D As v`: the vector `v` is read where the evaluations are, or its area is one of `As`.

## Main statements
* `limb_ok`: a limb of a vector can be read.
* `gate_reads`: **every word that a gate identity reads is there.**

## Proof strategy
A vector that is not read where the evaluations are has an area, whose words were written by
hypothesis. For an expression: by induction, from the lists of what it uses (`reads`, `sumVecs`,
`tables`, `runs`, `consts`), each of which is a part of the program's list.

## Assumptions
`Sound` and `HelpersIn`; they are proved for the plan of a key in `OfPlan.lean` and `Names.lean` of
this directory.

## Not covered
Nothing.

## References
`Midfall/Proofs/Quotient/Direct/Program.lean`, `Midfall/Proofs/Quotient/Direct/Uses.lean`; PLAN §3,
decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm
open Midfall.Proofs.Quotient.Direct

variable {p : ℕ}

/-- **What is known of a placed program**: the planner made the program, and every evaluation that
    it reads is a word of the region `data`. -/
structure Sound (D : Placed p) : Prop where
  /-- The vectors and buckets are in order. -/
  clean : Clean D.P
  /-- Every coefficient list has the length of what it is multiplied with. -/
  fitted : ∀ g ∈ D.P.gates, g.expr.Fitted
  /-- The limbs of the vectors are words of `data`. -/
  limb : ∀ v ∈ D.P.bases, ∀ i < v.len, InData D.A.toMainMap (D.addr (v.read i))
  /-- So are the other evaluations and the challenges. -/
  read : ∀ g ∈ D.P.gates, ∀ s ∈ g.expr.reads, InData D.A.toMainMap (D.addr s)

/-- **The functions of the gates are in the table of functions**: one for each identity, and the
    helpers of the sizes that the gates need. -/
structure HelpersIn (C : Ctx) (D : Placed p) : Prop where
  /-- The identities. -/
  ids : ∀ g ∈ D.P.gates.zipIdx,
    C.F.lookup (identityName g.2) = some (identityPF D g.2 g.1).sig.2
  /-- `sum_exprs`. -/
  sums : ∀ c ∈ D.P.runs, c.1 = .linear →
    C.F.lookup (sumName D c.2.length) = some (sumPF D c.2.length).sig.2
  /-- `sum_exprs_by_degree`. -/
  degrees : ∀ c ∈ D.P.runs, c.1 = .byDegree →
    C.F.lookup (degreeName D c.2.length) = some (degreePF D c.2.length).sig.2
  /-- `pair_wise_prod_by_degree`. -/
  products : ∀ t ∈ D.P.tables, C.F.lookup (productName D t.2.1.len t.2.2.len) =
    some (productPF D (t.2.1.len, t.2.2.len)).sig.2

/-- **The limbs of `v` are where they are read**: at the evaluations, or in an area that is
    written. -/
def Written (D : Placed p) (As : List (Area (Fr p))) (v : Limbs (Fr p)) : Prop :=
  D.adjacent v = true ∨ Area.vec v ∈ As

variable {C : Ctx} {D : Placed p} {z y : Nat} {As : List (Area (Fr p))} {S : DSet}

/-- **A limb of a vector can be read.** -/
theorem limb_ok (h : Fits C.L D) (hD : Sound D) (hM : Mem C.L D z y As S) {v : Limbs (Fr p)}
    (hv : v ∈ D.P.vectors) (hw : Written D As v) {i : Nat} (hi : i < v.len) :
    Readable C.L S (D.vecAddr v + 32 * i) (D.limbAt v i) := by
  -- Strategy: in place, limb `i` is the word 32·i after limb 0, an evaluation; else it is word `i`
  -- of the vector's area.
  cases ha : D.adjacent v with
  | true =>
      have h1 := ha
      simp only [Placed.adjacent, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
        List.mem_range, beq_iff_eq] at h1
      have hr := hM.read_data h (hD.limb v (vectors_plain hv h1.1) i hi)
      simp only [Placed.vecAddr, Placed.limbAt, ha, ite_true]
      rw [← h1.2 i hi]
      exact hr
  | false =>
      have hA : Area.vec v ∈ As := hw.resolve_left (by simp [ha])
      simp only [Placed.vecAddr, Placed.limbAt, ha, Bool.false_eq_true, ite_false]
      exact hM.read_area h hA hi

/-- The constants that are written by themselves are among those of the expression. -/
theorem consts_sub : ∀ (e : DExpr (Fr p)), e.consts ⊆ e.constsShifts
  | .const _ | .one | .read _ | .pairs .. => fun _ h => h
  | .sum .. => fun _ h => by simp [DExpr.consts] at h
  | .neg a => consts_sub a
  | .add a b | .mul a b => fun _ h => by
      simp only [DExpr.consts, DExpr.constsShifts, List.mem_append] at h ⊢
      exact h.imp (fun h => consts_sub a h) fun h => consts_sub b h

/-- **The words that an expression of gate `g` reads are there**, if its evaluations are words of
    `data`, its vectors and tables are written, and its lists and constants are in the program's. -/
theorem expr_reads (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D)
    (hM : Mem C.L D z y As S) {g : Nat} {e : DExpr (Fr p)} (h1 : e.Fitted)
    (h2 : ∀ s ∈ e.reads, InData D.A.toMainMap (D.addr s))
    (h3 : ∀ v ∈ e.sumVecs, v ∈ D.P.vectors ∧ Written D As v)
    (h4 : ∀ t ∈ e.tables, Area.tab (g, t) ∈ As) (h5 : ∀ c ∈ e.runs, c ∈ D.P.runs)
    (h6 : ∀ c ∈ e.consts, DProgram.pooled c = true → c ∈ D.P.pool) : EOk C D S g e := by
  have both : ∀ {a b : DExpr (Fr p)}, (∀ v ∈ a.sumVecs ++ b.sumVecs, v ∈ D.P.vectors ∧
      Written D As v) → (∀ v ∈ a.sumVecs, v ∈ D.P.vectors ∧ Written D As v) ∧
        ∀ v ∈ b.sumVecs, v ∈ D.P.vectors ∧ Written D As v := fun h =>
    ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩
  induction e with
  | const c => exact fun hc => hM.pool h (h6 c (by simp [DExpr.consts]) hc)
  | one => trivial
  | read s => exact hM.read_data h (h2 s (by simp [DExpr.reads]))
  | neg a ih => exact ih h1 h2 h3 h4 h5 h6
  | add a b iha ihb | mul a b iha ihb =>
      have h3 := both h3
      simp only [DExpr.reads, DExpr.tables, DExpr.runs, DExpr.consts, List.mem_append, or_imp,
        forall_and] at h2 h4 h5 h6
      exact ⟨iha h1.1 h2.1 h3.1 h4.1 h5.1 h6.1, ihb h1.2 h2.2 h3.2 h4.2 h5.2 h6.2⟩
  | sum cs v =>
      have hr := h5 (.linear, cs) (by simp [DExpr.runs])
      obtain ⟨v1, v2⟩ := h3 v (by simp [DExpr.sumVecs])
      have h1 : cs.length = v.len := h1
      have hs := hH.sums _ hr rfl
      exact ⟨hr, fun i hi => limb_ok h hD hM v1 v2 (h1 ▸ hi), hs⟩
  | pairs cs x y =>
      have hr := h5 (.byDegree, cs) (by simp [DExpr.runs])
      have h1 : cs.length = x.len + y.len - 1 := h1
      have ht : Area.tab (g, x, y) ∈ As := h4 (x, y) (by simp [DExpr.tables])
      have hs := hH.degrees _ hr rfl
      refine ⟨hr, fun i hi => ?_, hs⟩
      have hi : i < (Area.tab (g, x, y)).size := by simp only [Area.size]; omega
      exact hM.read_area h ht hi

/-- **Every word that a gate identity reads is there**, if the vectors of its sums and the tables of
    its gate are written. -/
theorem gate_reads (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D)
    (hM : Mem C.L D z y As S) {g : GateFn (Fr p)} (hg : g ∈ D.P.gates)
    (hv : ∀ v ∈ g.expr.sumVecs, Written D As v)
    (ht : ∀ t ∈ g.expr.tables, Area.tab (g.gate, t) ∈ As) : EOk C D S g.gate g.expr := by
  refine expr_reads h hD hH hM (hD.fitted g hg) (hD.read g hg) (fun v hv' => ⟨?_, hv v hv'⟩) ht
    (fun c hc => ?_) fun c hc hp => ?_
  · cases hs : v.shift with
    | none => have := hD.clean.vec_base hg hv'; rwa [base_self hs] at this
    | some s => exact List.mem_append_right _ (vec_shift hg hv' (by simp [hs]))
  · exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨g, hg, hc⟩)
  · exact List.mem_eraseDups.mpr (List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨g, hg, consts_sub _ hc⟩, hp⟩)

end Midfall.Proofs.Coverage.Direct
