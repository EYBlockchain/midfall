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
* `RomMem`: the words of the read-only region that `D` has hold the payload (SPEC §7.1).
* `TabMem`: the words of the fixed tables that `D` has hold the tables' values.
* `DInv`: memory holds the store on `D`, `RomMem` and `TabMem`. (The store read off memory,
  `Store.ofMem`, is in `Midfall.Ir.Layout`.)

## Main statements
* `DInv.start`: at the start every slot is meaningful for the store read off memory.
* `DInv.write`: after a write that changes memory only inside the bytes of a run of slots.
* `RomMem.write`: the read-only clause after a write to another region, or after the key load.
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

/-- **The read-only clause** (SPEC §7.1): every valid word of the read-only region that `D`
    has holds, in memory, the payload's bytes. A write to another region that overlaps such a word
    removes it from `D` (`DSet.has_write`), so only the load can make it meaningful again. -/
def RomMem (L : Layout) (D : DSet) (mem : Nat → UInt8) : Prop :=
  ∀ ro, L.rom = some ro → ∀ i, i < (L.region ro.name).words → D.has L ro.name i = true →
    ∀ k, k < 32 → mem (L.addr ro.name i + k) = byteFrom ro.bytes (32 * i + k)

/-- **The table clause** (PLAN §3 decision 62): every meaningful word of a fixed table has, in the
    store, the value the table gives it. The check only accepts a store of that value
    (`AExpr.fits`), and any other write to the word makes it meaningless. -/
def TabMem (L : Layout) (D : DSet) (σ : Store) : Prop :=
  ∀ t ∈ L.tabs, ∀ i v, t.2[i]? = some v → D.has L t.1 i = true →
    σ (.mem t.1 i) = BitVec.ofNat 256 v

/-- **Memory holds the store on `D`**, the read-only words of `D` hold the payload, and the table
    words of `D` hold the tables' values. -/
def DInv (L : Layout) (D : DSet) (σ : Store) (mem : Nat → UInt8) : Prop :=
  (∀ r i, D.has L r i = true → loadWord mem (L.addr r i) = σ (.mem r i)) ∧ RomMem L D mem ∧
    TabMem L D σ

/-- A layout without a read-only region: the read-only clause holds of everything. -/
theorem RomMem.none {L : Layout} (h : L.rom = none) (D : DSet) (mem : Nat → UInt8) :
    RomMem L D mem := fun ro hr => by rw [h] at hr; cases hr

/-- A region that the check calls writable is not the read-only one. -/
theorem Layout.not_rom {L : Layout} {r : RegionName} (h : L.isRom r = false) :
    ∀ ro, L.rom = some ro → r ≠ ro.name := by
  intro ro hr he
  simp [Layout.isRom, hr, he] at h

/-- A region that the check calls writable is not a fixed table. -/
theorem Layout.not_tab {L : Layout} {r : RegionName} (h : L.isRom r = false) :
    ∀ t ∈ L.tabs, r ≠ t.1 := by
  intro t ht he
  simp only [Layout.isRom, Layout.isTab, Bool.or_eq_false_iff, List.any_eq_false,
    decide_eq_true_eq] at h
  exact h.2 t ht he.symm

/-- **At the start, every slot is meaningful** for the store read off memory, if the read-only
    clause holds (it does when the layout has no read-only region, `RomMem.none`) and the layout
    has no fixed table. -/
theorem DInv.start (L : Layout) (mem : Nat → UInt8) (hR : RomMem L DSet.all mem)
    (hT : L.tabs = []) : DInv L DSet.all (Store.ofMem L mem) mem :=
  ⟨fun _ _ _ => rfl, hR, fun t ht => by rw [hT] at ht; cases ht⟩

/-- `DInv` survives joining with any set, on the left. -/
theorem DInv.join_left {L : Layout} {D1 D2 : DSet} {σ : Store} {m : Nat → UInt8}
    (h : DInv L D1 σ m) : DInv L (D1.join D2) σ m :=
  ⟨fun r i hi => h.1 r i (DSet.has_join_left hi),
    fun ro hr i hi hd => h.2.1 ro hr i hi (DSet.has_join_left hd),
    fun t ht i v hv hd => h.2.2 t ht i v hv (DSet.has_join_left hd)⟩

/-- `DInv` survives joining with any set, on the right. -/
theorem DInv.join_right {L : Layout} {D1 D2 : DSet} {σ : Store} {m : Nat → UInt8}
    (h : DInv L D2 σ m) : DInv L (D1.join D2) σ m :=
  ⟨fun r i hi => h.1 r i (DSet.has_join_right hi),
    fun ro hr i hi hd => h.2.1 ro hr i hi (DSet.has_join_right hd),
    fun t ht i v hv hd => h.2.2 t ht i v hv (DSet.has_join_right hd)⟩

/-- **The read-only clause after a write** of the run `r₀[i₀] … r₀[i₀+w-1]`:
    memory changed only inside the run's bytes (`hout`); if the run is the read-only region's, its
    bytes are the payload's (`hrom`). Then every read-only word still meaningful after the write
    (`D.write`, which forgets every slot whose bytes overlap the run) holds the payload: either it
    is in the run (by `hrom`), or its bytes are disjoint from the run and were unchanged. -/
theorem RomMem.write {L : Layout} {D : DSet} {m m' : Nat → UInt8} {r₀ : RegionName}
    {i₀ w : Nat} (h : RomMem L D m)
    (hout : ∀ a, ¬ (L.addr r₀ i₀ ≤ a ∧ a < L.addr r₀ i₀ + 32 * w) → m' a = m a)
    (hrom : ∀ ro, L.rom = some ro → r₀ = ro.name → ∀ k, k < 32 * w →
      m' (L.addr r₀ i₀ + k) = byteFrom ro.bytes (32 * i₀ + k)) :
    RomMem L (D.write L r₀ i₀ w) m' := by
  intro ro hr i hi hd k hk
  by_cases hn : ro.name = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w
  · obtain ⟨e, h1, h2⟩ := hn
    subst e
    have := hrom ro hr rfl (32 * (i - i₀) + k) (by omega)
    rw [show L.addr ro.name i₀ + (32 * (i - i₀) + k) = L.addr ro.name i + k by
      simp only [Layout.addr]; omega, show 32 * i₀ + (32 * (i - i₀) + k) = 32 * i + k by
      omega] at this
    exact this
  · rw [DSet.has_write] at hd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with h1 | ⟨h1, h2⟩
    · exact absurd h1 (fun h' => hn ⟨h'.1, h'.2⟩)
    · rw [← h ro hr i hi h1 k hk]
      refine hout _ ?_
      simp only [ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at h2
      simp only [Layout.addr] at *
      omega

/-- **`DInv` after a write** of the run `r₀[i₀] … r₀[i₀+w-1]`. Memory changed only inside the
    run's bytes; the run's slots read back as the new store says; every other slot keeps its store
    value; if the run is the read-only region's its bytes are the payload's (`hrom`), and if it is
    a fixed table's its words are the table's (`htab`). Then memory holds the new store on
    `D.write L r₀ i₀ w`. -/
theorem DInv.write {L : Layout} {D : DSet} {σ σ' : Store} {m m' : Nat → UInt8} {r₀ : RegionName}
    {i₀ w : Nat} (h : DInv L D σ m)
    (hout : ∀ a, ¬ (L.addr r₀ i₀ ≤ a ∧ a < L.addr r₀ i₀ + 32 * w) → m' a = m a)
    (hnew : ∀ k, k < w → loadWord m' (L.addr r₀ (i₀ + k)) = σ' (.mem r₀ (i₀ + k)))
    (hkeep : ∀ r i, ¬ (r = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w) → σ' (.mem r i) = σ (.mem r i))
    (hrom : ∀ ro, L.rom = some ro → r₀ = ro.name → ∀ k, k < 32 * w →
      m' (L.addr r₀ i₀ + k) = byteFrom ro.bytes (32 * i₀ + k))
    (htab : ∀ t ∈ L.tabs, r₀ = t.1 → ∀ i v, i₀ ≤ i → i < i₀ + w → t.2[i]? = some v →
      σ' (.mem r₀ i) = BitVec.ofNat 256 v) :
    DInv L (D.write L r₀ i₀ w) σ' m' := by
  -- Strategy: (1) a slot of the run reads back directly (`hnew` at `i - i₀`); (2) any other slot
  -- of the new set was in `D` with bytes outside the run's (`DSet.has_write`), so its word
  -- (`Word.loadWord_congr`) and its store value (`hkeep`) are unchanged. The read-only clause is
  -- `RomMem.write`; (3) a table word is in the run (`htab`) or was in `D` and keeps its value.
  refine ⟨fun r i hi => ?A, RomMem.write h.2.1 hout hrom, fun t ht i v hv hd => ?B⟩
  case B =>
    -- (3)
    by_cases hn : t.1 = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w
    · obtain ⟨e, h1, h2⟩ := hn
      rw [e]; exact htab t ht e.symm i v h1 h2 hv
    · rw [hkeep _ _ hn]
      rw [DSet.has_write] at hd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
      rcases hd with h1 | ⟨h1, _⟩
      · exact absurd h1 (fun h' => hn ⟨h'.1, h'.2⟩)
      · exact h.2.2 t ht i v hv h1
  case A =>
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
      · rw [← h.1 r i h1]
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
