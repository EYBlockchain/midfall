import Midfall.Gen.Assemble
import Midfall.Proofs.Coverage.Sections.Cuts

/-!
# Midfall.Proofs.Coverage.Sections.Slots: the main block's layout, and the slots a write keeps

## Purpose
Two things every section's proof needs, stated once. First, what the layout of a main block is, as
facts about its regions (`IsMain`), with the proof that the layout the assembler builds has them
(`isMain_ofRegions`). Second, the reading of the lower bound `persD` on the slots: the payload and
`data` are meaningful in it, and a write to any region keeps it as a lower bound, as long as the
write is inside its region and the regions are in order (`persD_write`). So a section's proof
tracks its own scratch only. Layer: coverage (SPEC §3, §11).

## Main definitions
* `IsMain L m`: `L` is the layout of a main block with the memory map `m`.
* `lowNames`: the names of the scratch regions below the payload.

## Main statements
* `isMain_ofRegions`: the assembler's layout is one.
* `MainMap.ok_iff`: the assembler's test of the map, as inequalities.
* `has_noneD`, `persD_data`, `persD_vk`, `persD_sel`, `persD_elim`: reading `persD`.
* `persD_write`: **a write keeps `persD`.** `persD_mono`: without the selector sums it is lower.

## Proof strategy
`persD` is `noneD` with two or three whole regions written, so membership is the closed form of a
write (`DSet.has_write_iff`) two or three times, and each fact is linear arithmetic on the regions'
bases (`omega`), from the order `MainMap.ok` gives.

## Assumptions
`m.ok = true` (the assembler tests it; `Midfall.Proofs.Lowering.mainMap_ok` proves it for every
`LayoutPlan` with two state words).

## References
`Midfall/Ir/Blocks/Regions.lean`; `Midfall/Gen/Assemble.lean` (`MainMap.ok`, `assembleParts`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen

/-! ### The layout of a main block -/

/-- The names of the scratch regions below the payload: one region, one name for each user. -/
def lowNames : List RegionName := ["tr", "acc", "pcs", "bat", "pair", "out"]

/-- **`L` is the layout of a main block with the memory map `m`**: each name of `MainMap.table` has
    its region, the read-only region is `vk` with the address variable `vk`, and the fixed tables
    are among the opening's eight. -/
structure IsMain (L : Layout) (m : MainMap) : Prop where
  /-- The words that outlive a block. -/
  dat : L.region "data" = ⟨m.dataBase, (m.sel - m.dataBase) / 32⟩
  /-- The key's payload. -/
  vk : L.region "vk" = ⟨m.vk, (m.dataBase - m.vk) / 32⟩
  /-- The selector sums. -/
  sel : L.region "sel" = ⟨m.sel, m.nsel⟩
  /-- The interpreter's accumulator. -/
  numer : L.region "numer" = ⟨m.numer, 1⟩
  /-- The powers of `y`. -/
  spow : L.region "spow" = ⟨m.spow, m.npow⟩
  /-- The interpreter's stack. -/
  stack : L.region "stack" = ⟨m.stack, (m.top - m.stack) / 32⟩
  /-- The scratch of `batch_invert`. -/
  inv : L.region "inv" = ⟨m.sel, (m.top - m.sel) / 32⟩
  /-- The frame of the last multiplication. -/
  msm : L.region "msm" = ⟨m.numer, (m.top - m.numer) / 32⟩
  /-- The scratch below the payload. -/
  low : ∀ r ∈ lowNames, L.region r = ⟨m.low, (m.vk - m.low) / 32⟩
  /-- The frame of `scalar_inv`. -/
  fr : L.region "fr" = ⟨m.frame, 6⟩
  /-- Solidity's free-memory pointer. -/
  fmp : L.region "fmp" = ⟨0x40, 1⟩
  /-- The opening's tables. -/
  ptr : ∀ s < 8, L.region (evalTab s) = ⟨m.numer, (m.top - m.numer) / 32⟩
  /-- The read-only region is the payload, and the variable of its address is `vk`. -/
  rom : ∃ pay, L.rom = some ⟨"vk", "vk", pay⟩
  /-- The fixed tables are among the opening's eight. -/
  tabs : ∀ t ∈ L.tabs, ∃ s < 8, t.1 = evalTab s

/-- The names of the opening's tables, written out. -/
theorem evalTab_names :
    (List.range 8).map evalTab = ["ptr0", "ptr1", "ptr2", "ptr3", "ptr4", "ptr5", "ptr6", "ptr7"] :=
  by decide

/-- A table's name is one of the eight. -/
theorem evalTab_mem {s : Nat} (hs : s < 8) :
    evalTab s ∈ ["ptr0", "ptr1", "ptr2", "ptr3", "ptr4", "ptr5", "ptr6", "ptr7"] := by
  rw [← evalTab_names]; exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩

/-- **The layout the assembler builds is the layout of a main block** (`assembleParts`): the
    table's names are distinct, so each name finds its own entry. Hypothesis `ht`: the fixed
    tables are among the opening's eight (`OpeningSchedule.tabs` names them `evalTab s`). -/
theorem isMain_ofRegions (m : MainMap) (pay : Array UInt8)
    (h : m.table.all (fun p => decide (p.2.base + 32 * p.2.words < 2 ^ 32)) = true)
    (tabs : List (RegionName × List Nat)) (ht : ∀ t ∈ tabs, ∃ s < 8, t.1 = evalTab s) :
    IsMain (Layout.ofRegions m.table (some ⟨"vk", "vk", pay⟩) h tabs) m := by
  have e : m.table = [("data", ⟨m.dataBase, (m.sel - m.dataBase) / 32⟩),
      ("vk", ⟨m.vk, (m.dataBase - m.vk) / 32⟩), ("sel", ⟨m.sel, m.nsel⟩), ("numer", ⟨m.numer, 1⟩),
      ("spow", ⟨m.spow, m.npow⟩), ("stack", ⟨m.stack, (m.top - m.stack) / 32⟩),
      ("inv", ⟨m.sel, (m.top - m.sel) / 32⟩), ("msm", ⟨m.numer, (m.top - m.numer) / 32⟩),
      ("tr", ⟨m.low, (m.vk - m.low) / 32⟩), ("acc", ⟨m.low, (m.vk - m.low) / 32⟩),
      ("pcs", ⟨m.low, (m.vk - m.low) / 32⟩), ("bat", ⟨m.low, (m.vk - m.low) / 32⟩),
      ("pair", ⟨m.low, (m.vk - m.low) / 32⟩), ("out", ⟨m.low, (m.vk - m.low) / 32⟩),
      ("fr", ⟨m.frame, 6⟩), ("fmp", ⟨0x40, 1⟩)] ++
      ["ptr0", "ptr1", "ptr2", "ptr3", "ptr4", "ptr5", "ptr6", "ptr7"].map fun n =>
        (n, ⟨m.numer, (m.top - m.numer) / 32⟩) := by
    rw [← evalTab_names]
    simp [MainMap.table, List.map_map, Function.comp_def]
  have hp : ∀ s < 8, (Layout.ofRegions m.table (some ⟨"vk", "vk", pay⟩) h tabs).region (evalTab s) =
      ⟨m.numer, (m.top - m.numer) / 32⟩ := by
    intro s hs
    have := evalTab_mem hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [Layout.ofRegions, e]
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp, ⟨pay, rfl⟩, ht⟩
  all_goals first
    | (simp only [Layout.ofRegions, e]; rfl)
    | (intro r hr
       simp only [lowNames, List.mem_cons, List.not_mem_nil, or_false] at hr
       simp only [Layout.ofRegions, e]
       rcases hr with h | h | h | h | h | h <;> rw [h] <;> rfl)

/-- **The assembler's test of the memory map, as inequalities**: the regions in use at the same
    time are in order, and every one starts at a word. -/
theorem MainMap.ok_iff (m : MainMap) : m.ok = true ↔
    (0x80 ≤ m.low ∧ m.low ≤ m.frame ∧ m.frame + 6 * 32 ≤ m.vk ∧ m.vk ≤ m.dataBase ∧
      m.dataBase ≤ m.sel ∧ m.sel + 32 * m.nsel ≤ m.numer ∧ m.numer + 32 ≤ m.spow ∧
      m.spow + 32 * m.npow ≤ m.stack ∧ m.stack ≤ m.top) ∧
    (m.low % 32 = 0 ∧ m.frame % 32 = 0 ∧ m.vk % 32 = 0 ∧ m.dataBase % 32 = 0 ∧ m.sel % 32 = 0 ∧
      m.numer % 32 = 0 ∧ m.spow % 32 = 0 ∧ m.stack % 32 = 0 ∧ m.top % 32 = 0) := by
  simp [MainMap.ok, and_assoc]

namespace IsMain
variable {L : Layout} {m : MainMap}

/-- The read-only region and its variable are called `vk`, and no table has an ordinary name: what
    the older triples ask of the layout. -/
theorem romNamed (h : IsMain L m) : L.RomNamed "vk" "vk" := by
  obtain ⟨pay, hp⟩ := h.rom
  refine ⟨fun ro hr => by rw [hp] at hr; cases hr; exact ⟨rfl, rfl⟩, fun t ht => ?_⟩
  obtain ⟨s, hs, e⟩ := h.tabs t ht
  have := evalTab_mem hs
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- A name other than `vk` may be declared and assigned. -/
theorem varFree (h : IsMain L m) {y : String} (hy : y ≠ "vk") : L.varFree y = true :=
  h.romNamed.varFree hy

/-- An ordinary region other than `vk` may be written. -/
theorem isRom (h : IsMain L m) {q : RegionName} (hq : q ≠ "vk")
    (hp : q ∈ Layout.plainNames := by decide) : L.isRom q = false :=
  h.romNamed.isRom hq hp

/-- The facts about `data`, `vk` and `sel` that reading `persD` needs, as numbers: their bases and
    sizes, in order. -/
theorem zone (h : IsMain L m) (hm : m.ok = true) :
    (L.region "vk").base + 32 * (L.region "vk").words ≤ (L.region "data").base ∧
    (L.region "data").base + 32 * (L.region "data").words ≤ (L.region "sel").base := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  simp only [h.vk, h.dat, h.sel]
  refine ⟨by omega, by omega⟩

end IsMain

/-! ### Reading `persD` -/

/-- In `noneD` a slot is meaningful only if its address is not one of memory. -/
theorem has_noneD (L : Layout) (r : RegionName) (i : Nat) :
    noneD.has L r i = !decide (L.addr r i < 2 ^ 256) := by
  simp [noneD, DSet.has, DEntry.meets]

/-- **What is meaningful in `persD`**: a word of `data`, of the payload, or (with `sel`) a selector
    sum; or a slot whose address is not one of memory. -/
theorem persD_elim {L : Layout} (sel : Bool)
    {r : RegionName} {i : Nat} (hh : (persD L sel).has L r i = true) :
    (r = "data" ∧ i < (L.region "data").words) ∨ (r = "vk" ∧ i < (L.region "vk").words) ∨
      (sel = true ∧ r = "sel" ∧ i < (L.region "sel").words) ∨ 2 ^ 256 ≤ L.addr r i := by
  have w1 : ∀ (D : DSet) (r₀ : RegionName) (n : Nat), (D.write L r₀ 0 n).has L r i = true →
      (r = r₀ ∧ i < n) ∨ D.has L r i = true := by
    intro D r₀ n hw
    rw [DSet.has_write_iff] at hw
    rcases hw with ⟨e, _, h2⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨e, by omega⟩
    · exact Or.inr h1
  have w0 : noneD.has L r i = true → 2 ^ 256 ≤ L.addr r i := by
    rw [has_noneD]; simp
  cases sel
  · simp only [persD, Bool.false_eq_true, ite_false] at hh
    rcases w1 _ _ _ hh with h | h
    · exact Or.inl h
    · rcases w1 _ _ _ h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (w0 h)))
  · simp only [persD, ite_true] at hh
    rcases w1 _ _ _ hh with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
    · rcases w1 _ _ _ h with h | h
      · exact Or.inl h
      · rcases w1 _ _ _ h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (w0 h)))

/-- Every word of `data` is meaningful in `persD`. -/
theorem persD_data {L : Layout} {m : MainMap} (h : IsMain L m) (hm : m.ok = true) (sel : Bool)
    {i : Nat} (hi : i < (L.region "data").words) : (persD L sel).has L "data" i = true := by
  have hz := h.zone hm
  cases sel <;>
    simp only [persD, Bool.false_eq_true, ite_false, ite_true, DSet.has_write_iff, true_and,
      Nat.zero_le, Nat.zero_add, String.reduceEq, false_and, false_or] <;> omega

/-- Every word of the payload is meaningful in `persD`. -/
theorem persD_vk {L : Layout} {m : MainMap} (h : IsMain L m) (hm : m.ok = true) (sel : Bool)
    {i : Nat} (hi : i < (L.region "vk").words) : (persD L sel).has L "vk" i = true := by
  have hz := h.zone hm
  cases sel <;>
    simp only [persD, Bool.false_eq_true, ite_false, ite_true, DSet.has_write_iff, true_and,
      Nat.zero_le, Nat.zero_add, String.reduceEq, false_and, false_or] <;> omega

/-- Every selector sum is meaningful in `persD` with `sel`. -/
theorem persD_sel {L : Layout} {i : Nat} (hi : i < (L.region "sel").words) :
    (persD L true).has L "sel" i = true := by
  simp only [persD, ite_true, DSet.has_write_iff, true_and, Nat.zero_le, Nat.zero_add]; omega

/-- **A write keeps `persD`.** If `D` has every slot of `persD` and the words `r[i … i+w-1]` are
    written, the result still has every slot of `persD`, when the written bytes are

    * words of `data` or of the payload, inside the region; or
    * below the payload; or
    * above `data`, and above the selector sums if `persD` has them.

    The two last cases are stated on addresses, for `omega`. Every write of the main block is of
    one of these kinds, given the order of the regions (`MainMap.ok`). -/
theorem persD_write {L : Layout} {m : MainMap} (h : IsMain L m) (hm : m.ok = true) {sel : Bool}
    {D : DSet} (hD : DLe L (persD L sel) D) (r : RegionName) (i w : Nat)
    (hw : (r = "data" ∧ i + w ≤ (L.region "data").words) ∨
      (r = "vk" ∧ i + w ≤ (L.region "vk").words) ∨
      L.addr r i + 32 * w ≤ (L.region "vk").base ∨
      ((L.region "sel").base + (if sel then 32 * (L.region "sel").words else 0) ≤ L.addr r i ∧
        L.addr r i + 32 * w ≤ 2 ^ 256)) :
    DLe L (persD L sel) (D.write L r i w) := by
  intro q j hq
  have hz := h.zone hm
  rw [DSet.has_write_iff]
  have hDq := hD q j hq
  simp only [Layout.addr] at hw
  rcases persD_elim sel hq with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, rfl, hj⟩ | ha
  · rcases hw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | hw | ⟨hw, _⟩
    · by_cases hin : i ≤ j ∧ j < i + w
      · exact Or.inl ⟨rfl, hin⟩
      · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by split at hw <;> omega⟩
  · rcases hw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | hw | ⟨hw, _⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · by_cases hin : i ≤ j ∧ j < i + w
      · exact Or.inl ⟨rfl, hin⟩
      · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by split at hw <;> omega⟩
  · rcases hw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | hw | ⟨hw, _⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by omega⟩
    · exact Or.inr ⟨hDq, by simp only [ite_true] at hw; omega⟩
  · refine Or.inr ⟨hDq, ?_⟩
    simp only [Layout.addr] at ha
    rcases hw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | hw | ⟨_, hw⟩
    · have := L.bounded "data"; omega
    · have := L.bounded "vk"; omega
    · have := L.bounded "vk"; omega
    · omega

end Midfall.Proofs.Coverage
