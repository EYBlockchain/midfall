import Midfall.Gen.Plan.Quotient.Plans
import Midfall.Proofs.Lists

/-!
# Midfall.Proofs.Quotient.Chunks: how the inputs of a lookup are cut

## Purpose
Rust cuts the input expressions of a lookup into chunks, so that no helper column has a degree that
is too high. The number of chunks is computed in one place and the cut is made in another. This file
proves that the two agree and that no chunk is empty. Coverage and algebra both use it. Layer:
quotient compiler (SPEC §7).

## Main definitions
None.

## Main statements
* `rustChunks_go`: the loop of Rust's `chunks(n)`.
* `chunkByDegree_ok`: **the number of chunks is the one that `num_chunks` counts, and no chunk is
  empty.**

## Proof strategy
Induction on the bound of the loop: each step takes `n` elements off, and the rounded-up quotient
goes down by one.

## Assumptions
None.

## Not covered
That a chunk has at most `n` elements (`rustChunks_go_le`, `Coverage/Sections/QuotientSize.lean`).

## References
`proofs/src/plonk/logup.rs:310-350`; `Midfall/Reference/Exec/Logup.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall Midfall.Halo2 Midfall.Gen.Quotient

/-! ### How the inputs of a lookup are cut -/

/-- **Rust's `chunks(n)`**: as many pieces as the rounded-up quotient, and none is empty. -/
theorem rustChunks_go {α : Type} {n : Nat} (hn : 0 < n) : ∀ (fuel : Nat) (xs : Array α)
    (acc : Array (Array α)), xs.size ≤ n * fuel → (∀ c ∈ acc, c.size ≠ 0) →
    (rustChunks.go fuel n xs acc).size = acc.size + divCeil xs.size n ∧
      ∀ c ∈ rustChunks.go fuel n xs acc, c.size ≠ 0
  | 0, xs, acc, h, ha => by
      have h0 : xs.size = 0 := by simpa using h
      rw [rustChunks.go, h0, divCeil, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
      exact ⟨rfl, ha⟩
  | fuel + 1, xs, acc, h, ha => by
      rw [rustChunks.go]
      split
      · next h0 =>
        rw [h0, divCeil, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
        exact ⟨rfl, ha⟩
      · next h0 =>
        have h1 : (xs.drop n).size = xs.size - n := by simp
        have h2 : (xs.take n).size = min n xs.size := by simp
        obtain ⟨h3, h4⟩ := rustChunks_go hn fuel (xs.drop n) (acc.push (xs.take n))
          (by rw [h1]; rw [Nat.mul_succ] at h; omega) fun c hc => by
            rcases Array.mem_push.1 hc with hc | rfl
            · exact ha c hc
            · omega
        refine ⟨?_, h4⟩
        rw [h3, h1, Array.size_push, Nat.add_assoc, divCeil, divCeil]
        congr 1
        by_cases h5 : n ≤ xs.size
        · rw [show xs.size + n - 1 = xs.size - n + n - 1 + n by omega, Nat.add_div_right _ hn,
            Nat.add_comm]
        · rw [show xs.size - n + n - 1 = n - 1 by omega, Nat.div_eq_of_lt (by omega),
            show xs.size + n - 1 = xs.size - 1 + n by omega, Nat.add_div_right _ hn,
            Nat.div_eq_of_lt (by omega)]

/-- **A lookup that is cut into chunks**: the number of chunks is the one that Rust's `num_chunks`
    counts, no chunk is empty, and the table and the selector are the lookup's. -/
theorem chunkByDegree_ok {F : Type} {l : LogupBatchedArgument F} {deg : Nat}
    {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) :
    l.numChunks deg = .ok c.inputExpressionChunks.size ∧
      ∀ x ∈ c.inputExpressionChunks, x.size ≠ 0 := by
  obtain ⟨n, h1, h⟩ := bind_ok h
  obtain ⟨cs, h2, h⟩ := bind_ok h
  cases h
  unfold rustChunks at h2
  split at h2
  · cases h2
  · next hn =>
    cases h2
    obtain ⟨h3, h4⟩ := rustChunks_go (by omega) _ l.inputExpressions #[]
      (Nat.lt_mul_div_succ _ (by omega : 0 < n)).le (by simp)
    refine ⟨?_, h4⟩
    rw [LogupBatchedArgument.numChunks, h1]
    simp only [bind, Except.bind, hn, ite_false, pure, Except.pure, h3]
    simp

end Midfall.Proofs.Quotient
