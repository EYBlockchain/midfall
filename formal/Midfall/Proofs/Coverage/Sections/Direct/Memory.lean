import Midfall.Gen.Plan.Direct.Place
import Midfall.Proofs.Quotient.Direct.Offset
import Midfall.Proofs.Coverage.Sections.Direct.Rules

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Memory: which words are written, and which can be read

## Purpose
Every statement of the direct quotient reads words that statements before it wrote. This file says
which words are meaningful at each point of the section (`Mem`), and that the generated address of
an evaluation, a limb, an entry of a table or a constant is the address of such a word. Layer:
coverage (SPEC §3, §11).

## Main definitions
* `InData m a`: `a` is the address of a word of the region `data`.
* `Fits L D`: **the layout `L` has the memory of the placed program `D`.**
* `Mem L D z y As S`: the slots `S` at some point of the section: the first `z` sums are zeroed, the
  first `y` powers and the areas `As` are written, besides what was there before.
* `Readable L S a w`: the word `w` (a region and a number) has the address `a` and is meaningful.
* `RomAt L S a v`: at the address `a` of the key's payload is the word `v`.

## Main statements
* `Mem.read_data`, `Mem.read_r`, `Mem.read_numer`, `Mem.read_sel`, `Mem.read_spow`,
  `Mem.read_area`: the words that can be read.
* `Mem.run`, `Mem.pool`: the words of the key's table.

## Proof strategy
`IsMain` gives the base and the size of each region, and `Fits` the order of the sums, the powers
and the areas. Then every claim is linear arithmetic on addresses, by the closed form of a write
(`DSet.has_write_iff`).

## Assumptions
`Fits`; it is proved for the plan of a key in `Sections/Direct/OfPlan.lean`.

## Not covered
What a write keeps: `Sections/Direct/Writes.lean`.

## References
`Midfall/Gen/Plan/Direct/Place.lean`; `Midfall/Ir/Blocks/Regions.lean`; PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct
open Midfall.Proofs.Quotient.Direct

/-! ### The facts of the layout -/

/-- **`a` is the address of a word of the region `data`** of the memory map `m`. -/
def InData (m : MainMap) (a : Nat) : Prop :=
  m.dataBase ≤ a ∧ (a - m.dataBase) % 32 = 0 ∧ a + 32 ≤ m.sel

/-- **The layout has the memory of the placed program**: the regions are those of the program's
    memory map, in the order that `Direct.Place` describes, and the key's payload has the table of
    constants after its 32 header words. -/
structure Fits {p : ℕ} (L : Layout) (D : Placed p) : Prop where
  /-- The regions are those of the map. -/
  main : IsMain L D.A.toMainMap
  /-- The regions are in order. -/
  ok : D.A.toMainMap.ok = true
  /-- The main sum is the word after the buckets. -/
  numer : D.A.numer = D.A.sel + 32 * D.A.nsel
  /-- There is one bucket for each selector column. -/
  nsel : D.A.nsel = D.P.cols.length
  /-- The powers of `y` start two words after the main sum. -/
  spow : D.A.spow = D.A.numer + 64
  /-- There is one power for each identity. -/
  npow : D.A.npow = D.P.m
  /-- The vectors and tables end before the scratch of the other identities. -/
  stack : D.A.numer + 32 * (2 + D.P.m + D.areaWords) ≤ D.A.stack
  /-- The challenge `y` is in `data`. -/
  y : InData D.A.toMainMap D.A.y
  /-- The result word is in `data`. -/
  quotEval : InData D.A.toMainMap D.A.quotEval
  /-- The payload has room for the table of constants. -/
  words : 32 + D.P.tableWords.length ≤ (L.region "vk").words
  /-- The table of constants is in the payload. -/
  table : ∀ ro, L.rom = some ro → ∀ i (h : i < D.P.tableWords.length),
    ro.wordAt (32 * (32 + i)) = BitVec.ofNat 256 (D.P.tableWords[i]).val

/-! ### Reading -/

/-- **The word `w`, a region and a number, has the address `a` and is meaningful in `S`.** -/
structure Readable (L : Layout) (S : DSet) (a : Nat) (w : RegionName × Nat) : Prop where
  /-- The address. -/
  addr : a = L.addr w.1 w.2
  /-- The word is inside its region. -/
  room : w.2 < (L.region w.1).words
  /-- It was written. -/
  has : S.has L w.1 w.2 = true

/-- **At the address `a` of the key's payload is the word `v`**, and it was loaded. -/
def RomAt (L : Layout) (S : DSet) (a v : Nat) : Prop :=
  romOk L S (BitVec.ofNat 256 a) .word v = true

/-- A load from an address that the check knows is accepted. -/
theorem Readable.ok {L : Layout} {S : DSet} {a : Nat} {w : RegionName × Nat}
    (h : Readable L S a w) {ns : List String} {K : List (String × U256)} {e : AExpr}
    (he : e.ok L (lb ns K S) = true) (hs : e.stat K = some (BitVec.ofNat 256 a)) :
    (AExpr.load e w.1 w.2).ok L (lb ns K S) = true :=
  ok_load he (by rw [hs, h.addr]) h.room h.has

/-- A read of the key's table from an address that the check knows is accepted. -/
theorem RomAt.ok {L : Layout} {S : DSet} {a v : Nat} (h : RomAt L S a v) {ns : List String}
    {K : List (String × U256)} {e : AExpr} (he : e.ok L (lb ns K S) = true)
    (hs : e.stat K = some (BitVec.ofNat 256 a)) :
    (AExpr.rom .word e v).ok L (lb ns K S) = true := by
  simp only [AExpr.ok, he, hs, show romOk L S (BitVec.ofNat 256 a) .word v = true from h,
    Bool.true_or, Bool.and_self]

/-! ### The slots of the section -/

/-- **The slots at some point of the section**, from its second statement on: `data` and the
    payload; the word with `r`; the first `z` of the sums (the buckets, then the main sum); the
    first `y` powers; the areas `As`. -/
structure Mem {p : ℕ} (L : Layout) (D : Placed p) (z y : Nat) (As : List (Area (Fr p)))
    (S : DSet) : Prop where
  /-- Every word of `data`. -/
  dat : ∀ i < (L.region "data").words, S.has L "data" i = true
  /-- Every word of the payload. -/
  vk : ∀ i < (L.region "vk").words, S.has L "vk" i = true
  /-- Addresses that are none of memory. -/
  far : ∀ r i, 2 ^ 256 ≤ L.addr r i → S.has L r i = true
  /-- The word with `r`. -/
  r : S.has L "msm" 1 = true
  /-- The first buckets. -/
  sel : ∀ i < D.A.nsel, i < z → S.has L "sel" i = true
  /-- The main sum, the last one. -/
  numer : D.A.nsel < z → S.has L "numer" 0 = true
  /-- The first powers of `y`. -/
  spow : ∀ i < y, S.has L "spow" i = true
  /-- The areas are those of the program. -/
  sub : ∀ a ∈ As, a ∈ D.areas
  /-- The areas are written. -/
  area : ∀ a ∈ As, ∀ i < a.size, S.has L "msm" (D.areaAt a + i) = true

section
variable {p : ℕ} {L : Layout} {D : Placed p} {z y : Nat} {As : List (Area (Fr p))} {S : DSet}

/-- A word outside a write stays. -/
theorem has_write_keep {q r : RegionName} {i j w : Nat} (h : S.has L q j = true)
    (ha : L.addr q j + 32 ≤ L.addr r i ∨ L.addr r i + 32 * w ≤ L.addr q j) :
    (S.write L r i w).has L q j = true := by
  rw [DSet.has_write_iff]
  simp only [Layout.addr] at ha
  exact .inr ⟨h, by omega⟩

/-- A written word is meaningful. -/
theorem has_write_same {r : RegionName} {i j w : Nat} (h1 : i ≤ j) (h2 : j < i + w) :
    (S.write L r i w).has L r j = true := by
  rw [DSet.has_write_iff]
  exact .inl ⟨rfl, h1, h2⟩

/-- **The addresses of the regions**, and the inequalities between them. -/
theorem Fits.addrs (h : Fits L D) :
    (∀ i, L.addr "data" i = D.A.dataBase + 32 * i) ∧ (∀ i, L.addr "vk" i = D.A.vk + 32 * i) ∧
    (∀ i, L.addr "sel" i = D.A.sel + 32 * i) ∧ (∀ i, L.addr "numer" i = D.A.numer + 32 * i) ∧
    (∀ i, L.addr "spow" i = D.A.spow + 32 * i) ∧ (∀ i, L.addr "msm" i = D.A.numer + 32 * i) :=
  ⟨fun i => by rw [Layout.addr, h.main.dat], fun i => by rw [Layout.addr, h.main.vk],
    fun i => by rw [Layout.addr, h.main.sel], fun i => by rw [Layout.addr, h.main.numer],
    fun i => by rw [Layout.addr, h.main.spow], fun i => by rw [Layout.addr, h.main.msm]⟩

/-- The sizes of the regions, and the order of everything. -/
theorem Fits.order (h : Fits L D) :
    (L.region "data").words = (D.A.sel - D.A.dataBase) / 32 ∧
    (L.region "vk").words = (D.A.dataBase - D.A.vk) / 32 ∧
    (L.region "sel").words = D.A.nsel ∧ (L.region "numer").words = 1 ∧
    (L.region "spow").words = D.P.m ∧ (L.region "msm").words = (D.A.top - D.A.numer) / 32 ∧
    0x80 ≤ D.A.vk ∧ D.A.vk ≤ D.A.dataBase ∧ D.A.dataBase ≤ D.A.sel ∧
    D.A.numer = D.A.sel + 32 * D.A.nsel ∧ D.A.spow = D.A.numer + 64 ∧
    D.A.numer + 32 * (2 + D.P.m + D.areaWords) ≤ D.A.stack ∧ D.A.stack ≤ D.A.top ∧
    D.A.top < 2 ^ 32 + 32 := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff _).mp h.ok
  have hb := L.bounded "msm"
  rw [h.main.msm] at hb
  have h1 := h.numer
  have h2 := h.spow
  have h3 := h.stack
  refine ⟨by rw [h.main.dat], by rw [h.main.vk], by rw [h.main.sel], by rw [h.main.numer],
    by rw [h.main.spow]; exact h.npow, by rw [h.main.msm], ?_⟩
  simp only at hb
  omega

/-- The regions that the section writes are not read-only. -/
theorem Fits.isRom (h : Fits L D) {r : RegionName}
    (hr : r ∈ ["data", "sel", "numer", "spow", "msm"]) : L.isRom r = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact h.main.isRom (by decide)

/-- Every name but `vk` may be declared. -/
theorem Fits.free (h : Fits L D) {x : String} (hx : x ≠ "vk") : L.varFree x = true :=
  h.main.varFree hx

/-- **The slots after the store of `r`**, the first one of the section: those of the cut before the
    section, and the word with `r`. -/
theorem Mem.start (h : Fits L D) : Mem L D 0 0 [] ((persD L false).write L "msm" 1 1) where
  dat := fun i hi => has_write_keep (persD_data h.main h.ok false hi) (.inl (by
    have := h.order; rw [h.addrs.1, h.addrs.2.2.2.2.2]; omega))
  vk := fun i hi => has_write_keep (persD_vk h.main h.ok false hi) (.inl (by
    have := h.order; rw [h.addrs.2.1, h.addrs.2.2.2.2.2]; omega))
  far := fun r i hi => by
    have b1 := L.bounded "data"
    have b2 := L.bounded "vk"
    have := h.order
    have h0 : noneD.has L r i = true := by rw [has_noneD, decide_eq_false (by omega)]; rfl
    exact has_write_keep (has_write_keep (has_write_keep h0
      (.inr (by simp only [Layout.addr] at hi ⊢; omega)))
      (.inr (by simp only [Layout.addr] at hi ⊢; omega)))
      (.inr (by rw [h.addrs.2.2.2.2.2]; omega))
  r := has_write_same (Nat.le_refl _) (Nat.lt_succ_self _)
  sel := fun _ _ hz => absurd hz (Nat.not_lt_zero _)
  numer := fun hz => absurd hz (Nat.not_lt_zero _)
  spow := fun _ hy => absurd hy (Nat.not_lt_zero _)
  sub := fun _ ha => absurd ha List.not_mem_nil
  area := fun _ ha => absurd ha List.not_mem_nil

/-- **At the end of the section the next cut's slots are there.** -/
theorem Mem.finish (h : Fits L D) (hM : Mem L D (D.A.nsel + 1) y As S) :
    DLe L (persD L true) S := by
  intro r i hi
  obtain ⟨-, -, hs, -⟩ := h.order
  rcases persD_elim true hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨-, rfl, h1⟩ | h1
  · exact hM.dat i h1
  · exact hM.vk i h1
  · exact hM.sel i (by omega) (by omega)
  · exact hM.far r i h1

/-! ### What can be read -/

/-- An evaluation. -/
theorem Mem.read_data (h : Fits L D) (hM : Mem L D z y As S) {a : Nat}
    (ha : InData D.A.toMainMap a) : Readable L S a ("data", dataIx D.A.dataBase a) := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hw : dataIx D.A.dataBase a < (L.region "data").words := by
    rw [h.order.1, dataIx]; omega
  exact ⟨by rw [h.addrs.1, dataIx]; omega, hw, hM.dat _ hw⟩

/-- The word with `r`. -/
theorem Mem.read_r (h : Fits L D) (hM : Mem L D z y As S) :
    Readable L S (D.msmAddr 1) ("msm", 1) := by
  obtain ⟨-, -, -, -, -, o6, -⟩ := h.order
  have := h.order
  exact ⟨by rw [h.addrs.2.2.2.2.2]; rfl, by rw [o6]; omega, hM.r⟩

/-- The main sum. -/
theorem Mem.read_numer (h : Fits L D) (hM : Mem L D z y As S) (hz : D.A.nsel < z) :
    Readable L S D.A.numer ("numer", 0) := by
  obtain ⟨-, -, -, o4, -⟩ := h.order
  exact ⟨by rw [h.addrs.2.2.2.1]; rfl, by rw [o4]; exact Nat.one_pos, hM.numer hz⟩

/-- A bucket. -/
theorem Mem.read_sel (h : Fits L D) (hM : Mem L D z y As S) {i : Nat} (hi : i < D.A.nsel)
    (hz : i < z) : Readable L S (D.A.sel + 32 * i) ("sel", i) := by
  obtain ⟨-, -, o3, -⟩ := h.order
  exact ⟨(h.addrs.2.2.1 i).symm, by rw [o3]; exact hi, hM.sel i hi hz⟩

/-- A power of `y`. -/
theorem Mem.read_spow (h : Fits L D) (hM : Mem L D z y As S) {i : Nat} (hi : i < y)
    (hy : i < D.P.m) : Readable L S (D.A.spow + 32 * i) ("spow", i) := by
  obtain ⟨-, -, -, -, o5, -⟩ := h.order
  exact ⟨(h.addrs.2.2.2.2.1 i).symm, by rw [o5]; exact hy, hM.spow i hi⟩

/-- The words of the areas are inside the region `msm`. -/
theorem Fits.area_room (h : Fits L D) {a : Area (Fr p)} (ha : a ∈ D.areas) :
    D.areaAt a + a.size ≤ (L.region "msm").words := by
  obtain ⟨-, -, -, -, -, o6, -⟩ := h.order
  have := h.order
  have := area_end D ha
  rw [o6]; omega

/-- A word of an area. -/
theorem Mem.read_area (h : Fits L D) (hM : Mem L D z y As S) {a : Area (Fr p)} (ha : a ∈ As)
    {i : Nat} (hi : i < a.size) :
    Readable L S (D.msmAddr (D.areaAt a) + 32 * i) ("msm", D.areaAt a + i) := by
  have := h.area_room (hM.sub a ha)
  exact ⟨by rw [h.addrs.2.2.2.2.2]; simp only [Placed.msmAddr]; omega,
    by simp only; omega, hM.area a ha i hi⟩

/-- **A word of the key's table.** -/
theorem Mem.rom (h : Fits L D) (hM : Mem L D z y As S) {i : Nat} {c : Fr p}
    (hi : D.P.tableWords[i]? = some c) : RomAt L S (D.constAddr i) c.val := by
  -- Strategy: the word lies in the payload, whose words are all meaningful; the operator `word`
  -- takes the whole word, which `Fits.table` gives.
  obtain ⟨hlt, hc⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨pay, hp⟩ := h.main.rom
  have hw := h.words
  have hb := L.bounded "vk"
  have ha := h.table _ hp i hlt
  have hv := h.main.vk
  have e : D.constAddr i = (L.region "vk").base + 32 * (32 + i) := by rw [hv]; rfl
  have e2 : (BitVec.ofNat 256 (D.constAddr i)).toNat = D.constAddr i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e3 : D.constAddr i - (L.region "vk").base = 32 * (32 + i) := by omega
  unfold RomAt romOk
  rw [hp]
  simp only [e2, e3, RomOp.len, RomOp.apply, ha, hc, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨by decide, by omega⟩, by omega⟩, hM.vk _ (by omega)⟩, hM.vk _ (by omega)⟩, trivial⟩

/-- **Coefficient `i` of a coefficient list**, in the key's table. -/
theorem Mem.run (h : Fits L D) (hM : Mem L D z y As S) {c : RunKind × List (Fr p)}
    (hc : c ∈ D.P.runs) {i : Nat} (hi : i < c.2.length) :
    RomAt L S (D.runAddr c + 32 * i) (c.2[i]).val := by
  have hf := flatMap_offset (fun c : RunKind × List (Fr p) => c.2) hi hc
  have e : D.runAddr c + 32 * i =
      D.constAddr (offsetOf (fun c => c.2.length) D.P.runs c + i) := by
    simp only [Placed.runAddr, Placed.constAddr]; omega
  rw [e]
  refine hM.rom h ?_
  rw [DProgram.tableWords, List.getElem?_append_left]
  · rw [hf, List.getElem?_eq_getElem hi]
  · exact (List.getElem?_eq_some_iff.mp (hf.trans (List.getElem?_eq_getElem hi))).1

/-- **A constant of the key's table.** -/
theorem Mem.pool (h : Fits L D) (hM : Mem L D z y As S) {c : Fr p} (hc : c ∈ D.P.pool) :
    RomAt L S (D.poolAddr c) c.val := by
  refine hM.rom h ?_
  rw [DProgram.tableWords, List.getElem?_append_right (by simp [List.length_flatMap]),
    List.length_flatMap, Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hc), List.getElem_idxOf]

end

end Midfall.Proofs.Coverage.Direct
