import Midfall.Ir.Layout
import Midfall.Proofs.Yul.Word

/-!
# Midfall.Proofs.Yul.Memory: memory holds the store on the meaningful slots

## Purpose
The reading of the check's meaningful-slot set in terms of the machine: `DInv L D σ mem` says that
every slot `D` has reads, in byte memory `mem`, the word the store `σ` gives it. This file proves
how that survives the three things the check does to `D` (start, write, join), and what the copy
built-ins leave in memory.

## Main definitions
* `DInv`: memory holds the store on `D`. (The store read off memory, `Store.ofMem`, is in
  `Midfall.Ir.Layout`.)

## Main statements
* `DInv.start`: at the start every slot is meaningful for the store read off memory.
* `DInv.write`: after a write that changes memory only inside the bytes of a run of slots.
* `DInv.join_left`, `DInv.join_right`: after a join.
* `loadWord_copyInto`, `loadWord_copyWithin`: words after `calldatacopy` and `mcopy`.

## Proof strategy
Everything goes through `DSet.has_write` and `DSet.has_join` (the closed forms of the set
operations) and `Word.loadWord_congr` (a word depends only on its 32 bytes).

## Assumptions
None.

## References
SPEC §5.2 (why slots are tracked), §5.6 (`DInv` is a conjunct of `Inv`). Transcribed from prototype
round 4a, `Proto/Code/Expr.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- **Memory holds the store on `D`.** -/
def DInv (L : Layout) (D : DSet) (σ : Store) (mem : Nat → UInt8) : Prop :=
  ∀ r i, D.has L r i = true → loadWord mem (L.addr r i) = σ (.mem r i)

/-- **At the start, every slot is meaningful** for the store read off memory. -/
theorem DInv.start (L : Layout) (mem : Nat → UInt8) : DInv L DSet.all (Store.ofMem L mem) mem :=
  fun _ _ _ => rfl

/-- `DInv` survives joining with any set, on the left. -/
theorem DInv.join_left {L : Layout} {D1 D2 : DSet} {σ : Store} {m : Nat → UInt8}
    (h : DInv L D1 σ m) : DInv L (D1.join D2) σ m := fun r i hi => h r i (DSet.has_join_left hi)

/-- `DInv` survives joining with any set, on the right. -/
theorem DInv.join_right {L : Layout} {D1 D2 : DSet} {σ : Store} {m : Nat → UInt8}
    (h : DInv L D2 σ m) : DInv L (D1.join D2) σ m := fun r i hi => h r i (DSet.has_join_right hi)

/-- **`DInv` after a write** of the run `r₀[i₀] … r₀[i₀+w-1]`. Memory changed only inside the
    run's bytes; the run's slots read back as the new store says; every other slot keeps its store
    value. Then memory holds the new store on `D.write L r₀ i₀ w`. -/
theorem DInv.write {L : Layout} {D : DSet} {σ σ' : Store} {m m' : Nat → UInt8} {r₀ : RegionName}
    {i₀ w : Nat} (h : DInv L D σ m)
    (hout : ∀ a, ¬ (L.addr r₀ i₀ ≤ a ∧ a < L.addr r₀ i₀ + 32 * w) → m' a = m a)
    (hnew : ∀ k, k < w → loadWord m' (L.addr r₀ (i₀ + k)) = σ' (.mem r₀ (i₀ + k)))
    (hkeep : ∀ r i, ¬ (r = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w) → σ' (.mem r i) = σ (.mem r i)) :
    DInv L (D.write L r₀ i₀ w) σ' m' := by
  -- Strategy: (1) a slot of the run reads back directly (`hnew` at `i - i₀`); (2) any other slot
  -- of the new set was in `D` with bytes outside the run's (`DSet.has_write`), so its word
  -- (`Word.loadWord_congr`) and its store value (`hkeep`) are unchanged.
  intro r i hi
  by_cases hn : r = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w
  · -- (1)
    obtain ⟨rfl, h1, h2⟩ := hn
    have := hnew (i - i₀) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  · -- (2)
    rw [hkeep r i hn]
    rw [DSet.has_write] at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    rcases hi with h1 | ⟨h1, h2⟩
    · exact absurd h1 (fun h' => hn ⟨h'.1, h'.2⟩)
    · rw [← h r i h1]
      refine Word.loadWord_congr _ _ _ (fun k hk => hout _ ?_)
      simp only [ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at h2
      omega

/-! ### Memory words after the copy built-ins -/

/-- The word at `dst + 32k` after `calldatacopy(dst, src, n)` is the calldata word at `src + 32k`,
    when the word lies inside the copied range. -/
theorem loadWord_copyInto (mem : Nat → UInt8) (dst src n k : Nat) (dat : List UInt8)
    (hk : 32 * k + 32 ≤ n) :
    loadWord (copyInto mem dst src n dat) (dst + 32 * k) = wordFrom dat (src + 32 * k) := by
  unfold loadWord wordFrom
  refine Word.foldl_congr _ _ _ (fun j hj acc => ?_) _
  have : j < 32 := List.mem_range.mp hj
  have hc : dst ≤ dst + 32 * k + j ∧ dst + 32 * k + j < dst + n := by omega
  simp only [copyInto, Nat.add_assoc, ite_eq_left (show dst ≤ dst + (32 * k + j) ∧
    dst + (32 * k + j) < dst + n by omega)]
  rw [show src + (dst + (32 * k + j) - dst) = src + 32 * k + j by omega, Nat.add_assoc]

/-- The word at `dst + 32k` after `mcopy(dst, src, n)` is the old word at `src + 32k`. -/
theorem loadWord_copyWithin (mem : Nat → UInt8) (dst src n k : Nat) (hk : 32 * k + 32 ≤ n) :
    loadWord (copyWithin mem dst src n) (dst + 32 * k) = loadWord mem (src + 32 * k) := by
  unfold loadWord
  refine Word.foldl_congr _ _ _ (fun j hj acc => ?_) _
  have : j < 32 := List.mem_range.mp hj
  simp only [copyWithin, Nat.add_assoc, ite_eq_left (show dst ≤ dst + (32 * k + j) ∧
    dst + (32 * k + j) < dst + n by omega)]
  rw [show src + (dst + (32 * k + j) - dst) = src + (32 * k + j) by omega]

end Midfall.Proofs.Yul
