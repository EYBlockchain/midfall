import Midfall.Proofs.Algebra.Stages.Direct.Identity
import Midfall.Proofs.Quotient.Fold

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Sums: the running sums

## Purpose
The result of the quotient block is a batched sum for the main accumulator and one for each bucket:
the value of identity `j` counts with the weight `y^(m-1-j)`. The direct quotient keeps these sums
with their final weights from the start. This file relates them, after some identities, to the
batched sums of these identities alone. Layer: algebra (SPEC §10).

## Main definitions
* `Target.In`: the target is the main sum or one of the buckets.
* `Sums l`: **the sums after the identities `l`**: the batched sum of `l`, times the power of `y`
  for the identities that are still to come.

## Main statements
* `batched_snoc`: one more identity in a batched sum.
* `Sums.add`: **adding `y^(m-1-j) · v` to its sum adds the identity.**
* `Sums.total`: after all identities the sums are the batched sums.

## Proof strategy
`Σ_{i<j} y^(j-1-i)·v_i`, times `y^(m-j)`, is `Σ_{i<j} y^(m-1-i)·v_i`. The rest is `ring`.

## Assumptions
None.

## Not covered
Where the values come from.

## References
`Midfall/Proofs/Quotient/Fold.lean` (`batched`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Assumptions (r)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient (batched)

/-- **One more identity in a batched sum**: the sum times `y`, plus the value if it has the key. -/
theorem batched_snoc {K : Type} [DecidableEq K] (y : Scal) (k : K) (l : List (K × Scal))
    (t : K × Scal) : batched y k (l ++ [t]) = batched y k l * y + if t.1 = k then t.2 else 0 := by
  induction l with
  | nil => simp [batched]
  | cons u l ih =>
      rw [List.cons_append, batched, ih, batched, List.length_append, List.length_singleton]
      split <;> ring

variable {D : Placed r} {y : Scal}

/-- **The target is the main sum or one of the buckets** of the program. -/
def _root_.Midfall.Gen.Quotient.Target.In (D : Placed r) (t : Target) : Prop :=
  ∀ s, t = .sel s → s < D.P.cols.length

/-- **The sums after the identities `l`**: for each target the batched sum of `l`, times the power
    of `y` for the identities that are still to come. -/
def Sums (D : Placed r) (y : Scal) (l : List (Target × Scal)) (σ : Store) : Prop :=
  ∀ t : Target, t.In D → σ (accSlot t) = wd (batched y t l * y ^ (D.P.m - l.length))

/-- The sums stay if neither the main sum nor a bucket is written. -/
theorem Sums.keep {l : List (Target × Scal)} {σ σ' : Store} (h : Sums D y l σ)
    (hf : ∀ t, σ' (accSlot t) = σ (accSlot t)) : Sums D y l σ' := fun t ht => (hf t).trans (h t ht)

/-- **Adding a term to its sum adds the identity.** -/
theorem Sums.add {l : List (Target × Scal)} {σ : Store} (h : Sums D y l σ) (hl : l.length < D.P.m)
    (t : Target × Scal) : Sums D y (l ++ [t]) (σ.set (accSlot t.1)
      (wd (batched y t.1 l * y ^ (D.P.m - l.length) + y ^ (D.P.m - 1 - l.length) * t.2))) := by
  intro u hu
  have hp : y ^ (D.P.m - l.length) = y ^ (D.P.m - 1 - l.length) * y := by
    rw [← pow_succ]; congr 1; omega
  have hq : D.P.m - (l ++ [t]).length = D.P.m - 1 - l.length := by
    rw [List.length_append, List.length_singleton]; omega
  rw [hq, batched_snoc]
  by_cases e : t.1 = u
  · subst e
    simp only [Store.set, ite_true]
    rw [hp]; congr 1; ring
  · have : accSlot u ≠ accSlot t.1 := fun h => e (accSlot_inj h).symm
    simp only [Store.set, this, ite_false, e, add_zero]
    rw [h u hu, hp]; congr 1; ring

/-- **After all identities the sums are the batched sums.** -/
theorem Sums.total {l : List (Target × Scal)} {σ : Store} (h : Sums D y l σ)
    (hl : l.length = D.P.m) {t : Target} (ht : t.In D) : σ (accSlot t) = wd (batched y t l) := by
  rw [h t ht, hl, Nat.sub_self, pow_zero, mul_one]

end Midfall.Proofs.Algebra.Stages.Direct
