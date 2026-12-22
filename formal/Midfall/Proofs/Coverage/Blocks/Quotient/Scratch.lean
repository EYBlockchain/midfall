import Midfall.Proofs.Coverage.Seq

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Scratch: the slots while generated code runs

## Purpose
The quotient is evaluated by the interpreter or by generated functions. In both, code adds to the
main accumulator `numer[0]` and uses the region `stack` as scratch, and must lose nothing else. This
file describes the slots that such code can rely on, and what its stores do to them. The
interpreter's bound `Dh` (`Setup.lean`) is one case. Layer: coverage (SPEC §3).

## Main definitions
* `Room`: where the data words and the scratch are, and how many words each has.
* `Dg L R X d`: the slots `X`, with the accumulator written, and of the scratch only its first `d`
  words.
* `Scratch L R`: the layout has the accumulator, and above it the scratch.

## Main statements
* `Scratch.has_stack`, `Scratch.has_numer`, `Scratch.has_keep`: what is meaningful in `Dg`.
* `Scratch.renumer`, `Scratch.spill`, `Scratch.restack`: a store into the accumulator, into the next
  scratch word, into a scratch word that was written.
* `Scratch.le`: fewer scratch words are a weaker bound.
* `Scratch.off`: without scratch words, no meaningful slot meets the scratch.
* `Scratch.sub`, `Scratch.idem`: `Dg` and the slots it is made from.

## Proof strategy
`DSet.has_write_iff` and `DSet.has_kill_iff` for the three operations of `Dg`, then linear
arithmetic on the addresses. The slot is one of the accumulator's, of the scratch, or another.

## Assumptions
None beyond `Scratch`.

## Not covered
Which region is where in a contract: `Setup.lean` for the interpreter, `Sections/Quotient/Env.lean`
for the main block.

## References
`Midfall/Ir/Blocks/Quotient/{Permutation,Lookup,Steps}.lean`; SPEC §7.1; PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir

/-- **The memory that generated code uses**: the data words, which it reads, and the scratch. -/
structure Room where
  /-- The address of the first data word. -/
  base : Nat
  /-- The number of data words. -/
  nd : Nat
  /-- The address of the first scratch word. -/
  stack : Nat
  /-- The number of scratch words. -/
  nst : Nat

/-- **The meaningful slots while generated code runs**: those of `X`, then the accumulator is
    written, then the scratch is forgotten, then its first `d` words are written. A slot of `X` that
    meets the accumulator or the scratch without being one of their words is forgotten. -/
def Dg (L : Layout) (R : Room) (X : DSet) (d : Nat) : DSet :=
  ((X.write L "numer" 0 1).kill R.stack (R.stack + 32 * R.nst)).write L "stack" 0 d

/-- **The layout `L` has the accumulator, one word, and above it the scratch of `R`.** -/
structure Scratch (L : Layout) (R : Room) : Prop where
  /-- The accumulator is one word. -/
  one : (L.region "numer").words = 1
  /-- It ends below the scratch. -/
  below : (L.region "numer").base + 32 ≤ R.stack
  /-- The scratch is where the region `stack` is. -/
  stack : L.region "stack" = ⟨R.stack, R.nst⟩

section
variable {L : Layout} {R : Room} {X : DSet}

/-- A scratch word that was written is meaningful. -/
theorem Scratch.has_stack {d k : Nat} (hk : k < d) : (Dg L R X d).has L "stack" k = true := by
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff]
  simp; omega

/-- The accumulator is meaningful. -/
theorem Scratch.has_numer (h : Scratch L R) (d : Nat) : (Dg L R X d).has L "numer" 0 = true := by
  have h1 := h.below
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff, h.stack]
  simp; omega

/-- **A slot of `X` stays meaningful** if it meets neither the accumulator nor the scratch. -/
theorem Scratch.has_keep (h : Scratch L R) {r : RegionName} {i : Nat} (hX : X.has L r i = true)
    (h1 : (L.region r).base + 32 * i + 32 ≤ (L.region "numer").base ∨
      (L.region "numer").base + 32 ≤ (L.region r).base + 32 * i)
    (h2 : (L.region r).base + 32 * i + 32 ≤ R.stack ∨
      R.stack + 32 * R.nst ≤ (L.region r).base + 32 * i) (d : Nat) (hd : d ≤ R.nst) :
    (Dg L R X d).has L r i = true := by
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff, h.stack]
  exact .inr ⟨⟨.inr ⟨hX, by omega⟩, by omega⟩, by omega⟩

/-- **A store into the accumulator keeps the slots.** -/
theorem Scratch.renumer (h : Scratch L R) (d : Nat) :
    DLe L (Dg L R X d) ((Dg L R X d).write L "numer" 0 1) := by
  intro r i hi
  have h1 := h.below; have h2 := h.stack; have h3 := h.one
  rw [DSet.has_write_iff]
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff, h2] at hi ⊢
  by_cases hs : r = "stack"
  · subst hs; simp [h2] at hi ⊢; grind
  by_cases hn : r = "numer"
  · subst hn; simp at hi ⊢; grind
  · simp [hs, hn] at hi ⊢; grind

/-- **A store into the next scratch word** makes one more of them meaningful. -/
theorem Scratch.spill (h : Scratch L R) (d : Nat) :
    DLe L (Dg L R X (d + 1)) ((Dg L R X d).write L "stack" d 1) := by
  intro r i hi
  have h1 := h.below; have h2 := h.stack
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff, h2] at hi ⊢
  by_cases hs : r = "stack"
  · subst hs; simp [h2] at hi ⊢; grind
  · simp [hs] at hi ⊢; grind

/-- **A store into a scratch word that was written keeps the slots.** -/
theorem Scratch.restack (h : Scratch L R) {i d : Nat} (hi : i < d) :
    DLe L (Dg L R X d) ((Dg L R X d).write L "stack" i 1) := by
  intro r j hj
  have h1 := h.below; have h2 := h.stack
  rw [DSet.has_write_iff]
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff, h2] at hj ⊢
  by_cases hs : r = "stack"
  · subst hs; simp [h2] at hj ⊢; grind
  · simp [hs] at hj ⊢; grind

/-- **Fewer scratch words are a weaker bound.** -/
theorem Scratch.le (h : Scratch L R) {d' d : Nat} (hd' : d' ≤ d) (hd : d ≤ R.nst) :
    DLe L (Dg L R X d') (Dg L R X d) := by
  intro r i hi
  have h1 := h.below; have h2 := h.stack
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff, h2] at hi ⊢
  by_cases hs : r = "stack"
  · subst hs; simp [h2] at hi ⊢; grind
  · simp [hs] at hi ⊢; grind

/-- **A slot that is meaningful with no scratch word does not meet the scratch.** -/
theorem Scratch.off (h : Scratch L R) {r : RegionName} {i : Nat}
    (hh : (Dg L R X 0).has L r i = true) : R.nst = 0 ∨
      (L.region r).base + 32 * i + 32 ≤ (L.region "stack").base ∨
      (L.region "stack").base + 32 * R.nst ≤ (L.region r).base + 32 * i := by
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff] at hh
  rw [h.stack] at hh ⊢
  simp only at hh ⊢
  omega

/-- **If the accumulator is meaningful in `X`, so is all of `Dg L R X 0`.** So code that ends above
    `Dg L R X 0` has lost nothing but slots that meet the accumulator or the scratch. -/
theorem Scratch.sub (hX : X.has L "numer" 0 = true) : DLe L (Dg L R X 0) X := by
  intro r i hi
  simp only [Dg, DSet.has_write_iff, DSet.has_kill_iff] at hi
  rcases hi with ⟨_, h1, h2⟩ | ⟨⟨⟨rfl, h1, h2⟩ | ⟨h0, -⟩, -⟩, -⟩
  · omega
  · obtain rfl : i = 0 := by omega
    exact hX
  · exact h0

/-- **Twice the same bound**: code that starts and ends above `Dg L R X 0` can be followed by code
    for the start slots `Dg L R X 0`. -/
theorem Scratch.idem (h : Scratch L R) :
    DLe L (Dg L R X 0) (Dg L R (Dg L R X 0) 0) := by
  intro r i hi
  have h1 := h.off hi
  have h2 := h.renumer (X := X) 0 r i hi
  rw [h.stack] at h1
  simp only at h1
  rw [Dg, DSet.has_write_iff, DSet.has_kill_iff, h.stack]
  exact .inr ⟨⟨h2, by omega⟩, by omega⟩

end

end Midfall.Proofs.Coverage.Qvm
