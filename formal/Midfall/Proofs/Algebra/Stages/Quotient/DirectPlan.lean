import Midfall.Gen.Plan.Build
import Midfall.Proofs.Algebra.Stages.QuotientGates
import Midfall.Proofs.Algebra.Stages.QuotientSum
import Midfall.Proofs.Algebra.Stages.Quotient.LookupEval
import Midfall.Proofs.QuotientPart

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.DirectPlan: the steps of the direct quotient's planner

## Purpose
The proofs about the permutation argument, the lookups, the trash arguments and the list of all
identities use facts about the plan that both quotients have (`QCommon`). This file gives these
facts for the direct quotient, and what its planner adds: the numbers of the identities, and the
gate polynomials with their targets. Layer: algebra (SPEC §10), part 1.

## Main statements
* `program_inv`: what the program has of the constraint system.
* `QCommon.of_direct`: **the common facts, for the direct quotient.**
* `gatePolys_ids`: the planner's gate polynomials are those of the interpreter's compiler.
* `numberLookups_same`, `numberLookups_numbered`, `numberTrash_same`, `numberTrash_numbered`: the
  lookups and trash arguments with numbers are the planned ones, and each has the number of its
  place.
* `gatePolys_values`, `direct_gates`: **the identities of the gates are the planner's polynomials**,
  in order, with the same target and the same value.
* `direct_counts`: the numbers of the program are those of the key.

## Proof strategy
Each step of a planner is a bind; its success is the success of all steps. The two compilers lower
the gate polynomials with the same function, `lowerN`; the lists differ only in what they keep for
each polynomial. The numbers are inductions over the lists.

## Assumptions
None.

## Not covered
The program of the gates: `Midfall/Proofs/Quotient/Direct/`. That it fits the memory map.

## References
`Midfall/Gen/Plan/Direct/{Recognize,Parts}.lean`; PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir.Qvm
open Midfall.Gen (Plan DirectPlan permQueried)
open Midfall.Gen.Quotient (Target selectorCols targetOf lowerN lower liftQ GateId QLayout countsOf
  permPlan lookupPlans trashTerms gateIdsOf)
open Midfall.Gen.Direct (gatePolys numberLookups numberTrash)
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### The steps -/

/-- **What the program has of the constraint system**: the gate polynomials with their targets,
    which the pass `recognize` changes into the program's expressions, in the same order; the
    numbers of the other identities; the columns of the simple selectors. -/
theorem program_inv {cs : ConstraintSystem (Fr r)} {L : QLayout} {deg : Nat}
    {P : Midfall.Gen.Direct.DProgram (Fr r)} (h : Midfall.Gen.Direct.program cs L deg = .ok P) :
    ∃ l, gatePolys cs L = .ok l ∧ countsOf cs deg = .ok P.counts ∧ P.cols = selectorCols cs ∧
      List.Forall₂ (fun g f => f.target = g.2.2.2.1 ∧
        f.expr = Midfall.Gen.Direct.recognize P.bases g.2.2.2.2) l P.gates := by
  obtain ⟨l, h1, h⟩ := bind_ok h
  obtain ⟨n, h2, h⟩ := bind_ok h
  cases h
  exact ⟨l, h1, h2, rfl, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => ⟨rfl, rfl⟩)⟩

/-! ### The gate polynomials -/

section Gates
variable {cs : ConstraintSystem (Fr r)} {L : QLayout}

/-- A pass succeeds if each of its steps does; `R` relates each element with one of another list,
    from which the success follows. -/
theorem mapM_some {ε α β γ : Type} {f : α → Except ε β} {R : α → γ → Prop} {l : List α}
    {m : List γ} (h : List.Forall₂ R l m) (hf : ∀ a c, R a c → ∃ b, f a = .ok b) :
    ∃ bs, l.mapM f = .ok bs := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons h _ ih =>
    obtain ⟨b, hb⟩ := hf _ _ h
    obtain ⟨bs, hs⟩ := ih
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hs]; rfl⟩

/-- One gate: all its polynomials were lowered, and all have the gate's target. -/
theorem gatePolys_spec {g : Gate (Fr r) × Nat}
    {l : List (Nat × Nat × Gate (Fr r) × Target × NExpr)}
    (h : (do let t ← targetOf (selectorCols cs) g.1
             g.1.polys.toList.zipIdx.mapM fun e : Expression (Fr r) × Nat => do
               Except.ok (g.2, e.2, g.1, t, ← liftQ (lowerN cs L e.1))) = .ok l) :
    ∃ t, targetOf (selectorCols cs) g.1 = .ok t ∧
      List.Forall₂ (fun e i => liftQ (lowerN cs L e) = .ok i.2.2.2.2 ∧ i.2.2.2.1 = t)
        g.1.polys.toList l := by
  obtain ⟨t, h1, h⟩ := bind_ok h
  refine ⟨t, h1, ?_⟩
  have h3 : g.1.polys.toList = g.1.polys.toList.zipIdx.map (·.1) := by simp
  rw [h3, List.forall₂_map_left_iff]
  have h4 := mapM_ok h
  refine h4.imp fun e i h => ?_
  obtain ⟨x, h2, h⟩ := bind_ok h
  cases h
  exact ⟨h2, rfl⟩

/-- **The planner's gate polynomials, one gate after the other.** -/
theorem gatePolys_gates {l : List (Nat × Nat × Gate (Fr r) × Target × NExpr)}
    (h : gatePolys cs L = .ok l) : ∃ gss, l = gss.flatten ∧
      List.Forall₂ (fun g l => ∃ t, targetOf (selectorCols cs) g = .ok t ∧ List.Forall₂
        (fun e i => liftQ (lowerN cs L e) = .ok i.2.2.2.2 ∧ i.2.2.2.1 = t) g.polys.toList l)
        cs.gates.toList gss := by
  obtain ⟨gss, h1, h⟩ := bind_ok h
  cases h
  refine ⟨gss, rfl, ?_⟩
  have h3 : cs.gates.toList = cs.gates.toList.zipIdx.map (·.1) := by simp
  rw [h3, List.forall₂_map_left_iff]
  exact (mapM_ok h1).imp fun _ _ => gatePolys_spec

/-- **Where the direct planner lowers the gates, the interpreter's compiler does too.** Used by
    `QCommon.of_direct`; the comparison with the Reference needs only that the gates were
    lowered. -/
theorem gatePolys_ids {l : List (Nat × Nat × Gate (Fr r) × Target × NExpr)}
    (h : gatePolys cs L = .ok l) : ∃ gs, Midfall.Gen.Quotient.gateIds cs L = .ok gs := by
  -- Strategy: gate by gate, polynomial by polynomial: where `lowerN` succeeds, `lower` does
  -- (`lowerN_lower`); the test of the gate's target is the same.
  obtain ⟨gss, -, h⟩ := gatePolys_gates h
  have h2 : ∀ g gs, (∃ t, targetOf (selectorCols cs) g = .ok t ∧ List.Forall₂
      (fun e (i : Nat × Nat × Gate (Fr r) × Target × NExpr) =>
        liftQ (lowerN cs L e) = .ok i.2.2.2.2 ∧ i.2.2.2.1 = t) g.polys.toList gs) →
      ∃ is, gateIdsOf cs L g = .ok is := by
    rintro g gs ⟨t, h1, h2⟩
    have h3 : ∃ is, g.polys.toList.mapM (fun e => do
        let x ← liftQ (lower cs L e)
        Except.ok (ε := Midfall.Gen.Quotient.CError) (GateId.mk t x)) = .ok is :=
      mapM_some h2 fun e i h4 => by
        obtain ⟨h5, -⟩ := lowerN_lower r_frMod (mapError_ok h4.1)
        exact ⟨_, by rw [h5]; rfl⟩
    obtain ⟨is, h3⟩ := h3
    exact ⟨is, by rw [gateIdsOf, h1]; exact h3⟩
  obtain ⟨gs, h3⟩ := mapM_some h h2
  exact ⟨gs.flatten, by rw [Midfall.Gen.Quotient.gateIds, h3]; rfl⟩

end Gates

/-! ### The common facts -/

section Common
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {d : DirectPlan}

/-- **The facts about the plan that both quotients have, for the direct quotient.**

    In words: let `p` be the planner's plan for the constraint system of the key `vk`, and let the
    planner of the direct quotient succeed on it with `d`. Then the permutation argument, the
    lookups and the trash arguments of `d` are the planned ones for this key, and every gate
    polynomial was lowered. All theorems on the families and on `quotientT` hold for them.

    For the interpreter see `QPlanned.common` (`QuotientPlan.lean`). -/
theorem QCommon.of_direct (h : p.directPlan = .ok d) (plan : ∃ I z, Plan.of I z = .ok p)
    (cs : p.input.vk.cs = vk.cs) (deg : p.input.vk.csDegree = vk.csDegree)
    (queried : permQueried vk.cs = true) : QCommon p vk d.perm d.lookups d.trash := by
  obtain ⟨h1, h2, h3, h4⟩ := directPlan_inv h
  obtain ⟨l, h5, -⟩ := program_inv h1
  rw [cs] at h1 h2 h3 h4 h5
  rw [deg] at h2 h3
  exact ⟨plan, cs, deg, queried, gatePolys_ids h5, h2, h3, h4⟩

/-- **The identities of the gates are the planner's polynomials.**

    In words: take a store with the block's inputs. The list of the gates' identities and the list
    of the planner's gate polynomials have the same length, and at each place the same target; the
    value of the identity is the value of the polynomial with the words of the store; and every
    query of the polynomial has its word (`QueriesOk`). Used by `direct_gates`. -/
theorem gatePolys_values {pp : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
    (S : QCommon p vk pp ls ts) {l : List (Nat × Nat × Gate (Fr r) × Target × NExpr)}
    (h : gatePolys vk.cs p.qLayout = .ok l) {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}
    {σ : Midfall.Ir.Store} (hi : QuotIn p (rd, lg) σ) :
    List.Forall₂ (fun t g => t.1 = g.2.2.2.1 ∧
        t.2 = g.2.2.2.2.den r (dataMem p.quotientMap.dataBase σ) ∧
        QueriesOk vk.cs p.qLayout (dataMem p.quotientMap.dataBase σ) g.2.2.2.2)
      (gateIdsT (idInOf p.protocol vk rd lg) vk.cs) l := by
  -- Strategy: gate by gate; in one gate, polynomial by polynomial (`lowered_val`).
  obtain ⟨gss, h0, h1⟩ := gatePolys_gates h
  clear h
  subst h0
  unfold gateIdsT
  generalize vk.cs.gates.toList = gs at h1
  induction h1 with
  | nil => exact .nil
  | cons h1 _ ih =>
    obtain ⟨t, h1, h2⟩ := h1
    refine List.rel_append ?_ ih
    rw [List.forall₂_map_left_iff, Gate.polynomials]
    refine h2.imp fun e i hi' => ?_
    obtain ⟨h3, h4⟩ := lowered_val S hi hi'.1
    exact ⟨(gateTargetT_eq h1).trans hi'.2.symm, h3, h4⟩

/-- **The identities of the gates, and the gates of the program.**

    In words: take a store with the block's inputs. The typed list of the gates' identities and the
    list of the program's gates have the same length, and at each place the same target; the
    expression of the program is what the pass `recognize` makes of a polynomial `n`; the value of
    the identity is the value of `n` with the words of the store; and every query of `n` has its
    word (`QueriesOk`).

    What it does not say: that the pass keeps the value (`Midfall/Proofs/Quotient/Direct/`). -/
theorem direct_gates (h : p.directPlan = .ok d) (S : QCommon p vk d.perm d.lookups d.trash)
    {rd : Reads (Fr r) G} {lg : Lagr (Fr r)} {σ : Midfall.Ir.Store}
    (hi : QuotIn p (rd, lg) σ) :
    List.Forall₂ (fun t f => t.1 = f.target ∧ ∃ n : NExpr,
        f.expr = Midfall.Gen.Direct.recognize d.program.bases n ∧
        t.2 = n.den r (dataMem p.quotientMap.dataBase σ) ∧
        QueriesOk vk.cs p.qLayout (dataMem p.quotientMap.dataBase σ) n)
      (gateIdsT (idInOf p.protocol vk rd lg) vk.cs) d.program.gates := by
  obtain ⟨l, h1, -, -, h2⟩ := program_inv (directPlan_inv h).1
  rw [S.cs] at h1
  refine List.forall₂_iff_get.2 ?_
  obtain ⟨l1, g1⟩ := List.forall₂_iff_get.1 (gatePolys_values S h1 hi)
  obtain ⟨l2, g2⟩ := List.forall₂_iff_get.1 h2
  refine ⟨l1.trans l2, fun i i1 i2 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := g1 i i1 (l1 ▸ i1)
  obtain ⟨b1, b2⟩ := g2 i (l1 ▸ i1) i2
  exact ⟨a1.trans b1.symm, _, b2, a2, a3⟩

/-- **The numbers of the program**: it has the columns of the key's simple selectors, and its counts
    are the numbers of identities of the three families. -/
theorem direct_counts (h : p.directPlan = .ok d) (S : QCommon p vk d.perm d.lookups d.trash) :
    d.program.cols = selectorCols vk.cs ∧
      countsOf vk.cs vk.csDegree = .ok d.program.counts := by
  obtain ⟨l, -, h1, h2, -⟩ := program_inv (directPlan_inv h).1
  rw [S.cs, S.deg] at h1
  rw [S.cs] at h2
  exact ⟨h2, h1⟩

end Common

/-! ### The numbers -/

/-- The lookups with numbers are the planned ones, but for the numbers. -/
theorem numberLookups_same : ∀ (n : Nat) (ls : List LookupPlan),
    List.Forall₂ (fun l' l => l' = { l with first := l'.first }) (numberLookups n ls) ls
  | _, [] => .nil
  | n, l :: ls => .cons rfl (numberLookups_same (n + 2 + (l.chunks.zip l.hs).length) ls)

/-- **Every lookup has the number of its place**: a lookup has two identities, and one for each
    chunk with a helper. -/
theorem numberLookups_numbered (F : Folding) : ∀ (n : Nat) (ls : List LookupPlan),
    Numbered (fun l => NumAt F l.first) (fun l => 2 + (l.chunks.zip l.hs).length) n
      (numberLookups n ls)
  | _, [] => trivial
  | n, l :: ls => ⟨.refl F n, by
      have h := numberLookups_numbered F (n + 2 + (l.chunks.zip l.hs).length) ls
      exact (Nat.add_assoc n 2 (l.chunks.zip l.hs).length) ▸ h⟩

/-- The trash arguments with numbers, one after the other. -/
theorem numberTrash_cons (n : Nat) (t : QTrash) (ts : List QTrash) :
    numberTrash n (t :: ts) = { t with first := n } :: numberTrash (n + 1) ts := by
  simp only [numberTrash, List.zipIdx_cons, List.map_cons, Nat.add_zero, Nat.zero_add,
    List.cons.injEq, true_and]
  rw [List.zipIdx_succ, List.map_map]
  exact List.map_congr_left fun x _ => by simp; omega

/-- The trash arguments with numbers are the planned ones, but for the numbers. -/
theorem numberTrash_same (n : Nat) (ts : List QTrash) :
    List.Forall₂ (fun t' t => t' = { t with first := t'.first }) (numberTrash n ts) ts := by
  induction ts generalizing n with
  | nil => exact .nil
  | cons t ts ih => rw [numberTrash_cons]; exact .cons rfl (ih _)

/-- **Every trash argument has the number of its place**; it has one identity. -/
theorem numberTrash_numbered (F : Folding) (n : Nat) (ts : List QTrash) :
    Numbered (fun t => NumAt F t.first) (fun _ => 1) n (numberTrash n ts) := by
  induction ts generalizing n with
  | nil => trivial
  | cons t ts ih => rw [numberTrash_cons]; exact ⟨.refl F n, ih _⟩

end Midfall.Proofs.Algebra.Stages
