import Midfall.Proofs.Coverage.Blocks.Quotient.Native
import Midfall.Proofs.Coverage.Sections.Quotient.Known
import Midfall.Ir.Blocks.Quotient.Steps

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Frame: the state of the families' code

## Purpose
The permutation argument, the lookups and the trash arguments are printed by the same emitters next
to the interpreter and in the functions of the direct quotient. In both places the code starts in
the same kind of state: the data words are meaningful, the scratch is free, and the identities are
added to the accumulator. This file describes that state for both ways to add the identities up
(`Folding`), and proves the triples of the statements that all these lines share. Layer: coverage
(SPEC §3).

## Main definitions
* `GS`: the state: the names, the known values, and `d` scratch words written.
* `Around G`: what the names and the known values around the code satisfy.
* `Weights`: the table of powers of `y` and the modulus's word are where the map has them, and
  written.
* `Env L m R X G`: what the layout `L` and the start slots `X` must give, for the fold `G`.
* `DataAt`: an address is that of a data word.
* `Folding.Has G k`: with the fold `G` there are at least `k` identities.

## Main statements
* `Env.of_main`: the layout of a main block gives an `Env`.
* `data_ok`, `stack_ok`, `numer_ok`: the loads are accepted.
* `Acc1.store_to`: a store of any accepted expression. `stack_put`: into the next scratch word.
* `Acc1.assign_keep`: an assignment to a name without a known value.
* `advance_ok`, `mainFold_ok`: the fold of the interpreter keeps the state.
* `familyFold_ok`: **the fold of an identity keeps the state**, for both ways to add up.

## Proof strategy
The slots are `Dg L R X d` (`Blocks/Quotient/Scratch.lean`): a store to the accumulator keeps them,
a store to `stack[d]` adds a word. Values that code computes are not known to the check, so a triple
only has to say which names are in scope. The address of a power of `y` is known to the check: the
address of the first identity's power, minus the offset that the loop's variable gives.

## Assumptions
`Env`.

## Not covered
The lines themselves: `Steps.lean`, `Perm.lean`, `Lookup.lean`. The gates, which only the
interpreter's block has: `Gates.lean`.

## References
`Midfall/Ir/Blocks/Quotient/Steps.lean` (the folds); Rust `src/lowering/quotient.rs` 957-1054,
1277-1286; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### The state -/

/-- **The fold `G` has at least `k` identities**: the table of powers has a word for each of the
    first `k`. The interpreter's fold has no table, so it says nothing there. -/
def Folding.Has (G : Folding) (k : Nat) : Prop := ∀ n, G = .weighted n → k ≤ n

/-- Fewer identities. -/
theorem Folding.Has.le {G : Folding} {k k' : Nat} (h : Folding.Has G k) (hk : k' ≤ k) :
    Folding.Has G k' := fun n hn => Nat.le_trans hk (h n hn)

/-- With Horner's rule there is no table, hence no condition. -/
theorem Folding.has_horner (k : Nat) : Folding.Has .horner k := fun _ h => by cases h

/-- The number of an identity outside a loop is among the first `k`. -/
theorem Folding.Has.site {G : Folding} {k b : Nat} (h : Folding.Has G k) (hb : b < k) :
    Folding.Has G ((⟨b, none⟩ : FoldSite).ix + 1) := h.le hb

/-- The number of an identity in a loop is among the first `k`; `v` is the value of the loop's
    variable. -/
theorem Folding.Has.loop {G : Folding} {k b v : Nat} {x : String} (h : Folding.Has G k)
    (hb : b + v < k) : Folding.Has G ((⟨b, some (x, v)⟩ : FoldSite).ix + 1) := h.le hb

section
variable (L : Layout) (m : MainMap) (R : Room) (X : DSet) (G : Folding)

/-- **The state of the code**: the names `ns`, the known values `K`, and of the memory the slots
    `X` with the accumulator, and the first `d` words of the scratch. -/
abbrev GS (ns : List String) (K : List (String × U256)) (d : Nat) : SState :=
  lb ns K (Dg L R X d)

/-- **The names and the known values around the code**: the modulus `r` is bound, for the
    interpreter's fold also the challenge `y`, and every known value is that of a name in scope. -/
structure Around (ns : List String) (K : List (String × U256)) : Prop where
  /-- The modulus. -/
  hr : "r" ∈ ns
  /-- The batching challenge. -/
  hy : G = .horner → "y" ∈ ns
  /-- The known values. -/
  keys : ∀ p ∈ K, p.1 ∈ ns ∧ look K p.1 = some p.2

/-- **The words that the weighted sum of `n` identities reads**: the powers `y^0, …, y^(n-1)` and
    the modulus, the word after the accumulator. They are where the map has them, between the
    accumulator and the scratch, and they are written. -/
structure Weights (n : Nat) : Prop where
  /-- The modulus's word is between the accumulator and the powers. -/
  below : m.numer + 64 ≤ m.spow
  /-- The powers end below the scratch. -/
  above : m.spow + 32 * n ≤ m.stack
  /-- The powers' region. -/
  spow : (L.region "spow").base = m.spow ∧ n ≤ (L.region "spow").words
  /-- The modulus's region starts at the accumulator. -/
  msm : (L.region "msm").base = m.numer ∧ 2 ≤ (L.region "msm").words
  /-- The powers are written. -/
  pow : ∀ k < n, X.has L "spow" k = true
  /-- So is the modulus. -/
  modulus : X.has L "msm" 1 = true

/-- **What the families' code needs of the layout and of the slots `X` it starts with**: names may
    be declared; the data words, the accumulator and the scratch are where the map has them, in this
    order; code may write the last two; the data words are written; and for the weighted sum, its
    words are (`Weights`). -/
structure Env : Prop where
  /-- The data words start where the map has them. -/
  base : R.base = m.dataBase
  /-- So does the scratch. -/
  base' : R.stack = m.stack
  /-- The scratch ends below `2^32`. -/
  small : m.stack + 32 * R.nst < 2 ^ 32
  /-- A name other than the key's address variable may be declared. -/
  free : ∀ {x : String}, x ≠ "vk" → L.varFree x = true
  /-- The data words. -/
  dat : L.region "data" = ⟨m.dataBase, R.nd⟩
  /-- The accumulator. -/
  numer : L.region "numer" = ⟨m.numer, 1⟩
  /-- The scratch. -/
  stack : L.region "stack" = ⟨m.stack, R.nst⟩
  /-- The data words are below the accumulator. -/
  under : m.dataBase + 32 * R.nd ≤ m.numer
  /-- The accumulator is below the scratch. -/
  above : m.numer + 32 ≤ m.stack
  /-- Code may write both. -/
  noRom : L.isRom "numer" = false ∧ L.isRom "stack" = false
  /-- The data words are written. -/
  words : ∀ i < R.nd, X.has L "data" i = true
  /-- The words of the weighted sum. -/
  weights : ∀ n, G = .weighted n → Weights L m X n

/-- **`p` is the address of a data word**: of a word of the region, and not between two words. -/
def DataAt (p : Nat) : Prop :=
  dataIx R.base p < R.nd ∧ R.base + 32 * dataIx R.base p = p

/-- `DataAt` is a comparison of numbers, so it can be decided. -/
instance (p : Nat) : Decidable (DataAt R p) := by unfold DataAt; infer_instance

/-- The data words and the scratch of a main block's map. -/
def mainRoom (m : MainMap) : Room :=
  ⟨m.dataBase, (m.sel - m.dataBase) / 32, m.stack, (m.top - m.stack) / 32⟩

end

section
variable {L : Layout} {m : MainMap} {R : Room} {X : DSet} {G : Folding} {F : Fns}
  {fs : Option (List String)} {ns : List String} {K : List (String × U256)} {d : Nat}

open Midfall.Proofs.Coverage in
/-- **The layout of a main block is an environment**, when the data words are written, and for the
    weighted sum of `n` identities the map has `n` powers after the two words of the accumulator and
    the modulus, and all these are written. -/
theorem Env.of_main (h : IsMain L m) (hm : m.ok = true) (ht : m.top < 2 ^ 32)
    (hd : ∀ i < (mainRoom m).nd, X.has L "data" i = true)
    (hw : ∀ n, G = .weighted n → m.numer + 64 ≤ m.spow ∧ n ≤ m.npow ∧
      (∀ k < n, X.has L "spow" k = true) ∧ X.has L "msm" 1 = true) :
    Env L m (mainRoom m) X G := by
  obtain ⟨⟨_, _, _, _, h1, h2, h3, h4, h5⟩, -⟩ := (MainMap.ok_iff m).mp hm
  refine ⟨rfl, rfl, ?_, h.varFree, h.dat, h.numer, h.stack, ?_, by omega,
    ⟨h.isRom (by decide), h.isRom (by decide)⟩, hd, fun n hn => ?_⟩
  · simp only [mainRoom]; omega
  · simp only [mainRoom]; omega
  · obtain ⟨w1, w2, w3, w4⟩ := hw n hn
    exact ⟨w1, by omega, by rw [h.spow]; exact ⟨rfl, w2⟩, by
      rw [h.msm]; exact ⟨rfl, by simp only; omega⟩, w3, w4⟩

/-- The layout has the accumulator, and above it the scratch. -/
theorem Env.scratch (E : Env L m R X G) : Scratch L R :=
  ⟨by rw [E.numer], by rw [E.numer, E.base']; exact E.above, by rw [E.stack, E.base']⟩

/-- A data word stays meaningful. -/
theorem Env.has_data (E : Env L m R X G) {i : Nat} (hi : i < R.nd) (hd : d ≤ R.nst) :
    (Dg L R X d).has L "data" i = true := by
  have h1 := E.under; have h2 := E.above
  refine E.scratch.has_keep (E.words i hi) ?_ ?_ d hd
  · rw [E.dat, E.numer]; simp only; omega
  · rw [E.dat, E.base']; simp only; omega

/-- A power of `y` stays meaningful. -/
theorem Weights.has_pow (E : Env L m R X G) {n : Nat} (W : Weights L m X n) {k : Nat} (hk : k < n)
    (hd : d ≤ R.nst) : (Dg L R X d).has L "spow" k = true := by
  have h1 := W.below; have h2 := W.above
  refine E.scratch.has_keep (W.pow k hk) ?_ ?_ d hd
  · rw [W.spow.1, E.numer]; simp only; omega
  · rw [W.spow.1, E.base']; omega

/-- The modulus's word stays meaningful. -/
theorem Weights.has_modulus (E : Env L m R X G) {n : Nat} (W : Weights L m X n) (hd : d ≤ R.nst) :
    (Dg L R X d).has L "msm" 1 = true := by
  have h1 := W.below; have h2 := W.above
  refine E.scratch.has_keep W.modulus ?_ ?_ d hd
  · rw [W.msm.1, E.numer]; simp only; omega
  · rw [W.msm.1, E.base']; omega

/-- One more name, whose value is not known. -/
theorem Around.cons (h : Around G ns K) (x : String) : Around G (x :: ns) K :=
  ⟨List.mem_cons_of_mem _ h.hr, fun e => List.mem_cons_of_mem _ (h.hy e),
    fun p hp => ⟨List.mem_cons_of_mem _ (h.keys p hp).1, (h.keys p hp).2⟩⟩

/-- More names, whose values are not known. -/
theorem Around.append (h : Around G ns K) : ∀ xs : List String, Around G (xs ++ ns) K
  | [] => h
  | x :: xs => (h.append xs).cons x

/-- A name that is not in scope has no known value. -/
theorem Around.look_none (h : Around G ns K) {x : String} (hx : x ∉ ns) : look K x = none := by
  cases e : look K x with
  | none => rfl
  | some v => exact absurd (h.keys _ (look_mem e)).1 hx

/-- **One more name with a known value.** -/
theorem Around.known (h : Around G ns K) {x : String} (hx : x ∉ ns) (v : U256) :
    Around G (x :: ns) ((x, v) :: K) := by
  refine ⟨List.mem_cons_of_mem _ h.hr, fun e => List.mem_cons_of_mem _ (h.hy e), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨List.mem_cons_self, by simp [look_cons]⟩
  · obtain ⟨h1, h2⟩ := h.keys p hp
    exact ⟨List.mem_cons_of_mem _ h1, by
      rw [look_cons, ite_eq_right fun e : x = p.1 => hx (e ▸ h1)]; exact h2⟩

/-! ### Loads -/

/-- **A load is accepted** when the check knows that the address is that of the word, and the word
    is meaningful. -/
theorem load_at {T : SState} {r : RegionName} {i n : Nat} {a : AExpr} (ha : a.ok L T = true)
    (hs : Holds T.K a n) (hn : n = L.addr r i) (hw : i < (L.region r).words)
    (hD : T.D.has L r i = true) : (AExpr.load a r i).ok L T = true := by
  rw [Holds, hn] at hs
  simp only [AExpr.ok, ha, hs, slotOk, hD, hw, decide_true, Bool.and_self]

/-- **A data word can be read** at an address whose value is known. -/
theorem data_at (E : Env L m R X G) {a : AExpr} {p : Nat} (ha : a.ok L (GS L R X ns K d) = true)
    (hs : Holds K a p) (hp : DataAt R p) (hd : d ≤ R.nst) :
    (AExpr.load a "data" (dataIx m.dataBase p)).ok L (GS L R X ns K d) = true := by
  rw [← E.base]
  exact load_at ha hs (by rw [Layout.addr, E.dat, ← E.base]; exact hp.2.symm)
    (by rw [E.dat]; exact hp.1) (E.has_data hp.1 hd)

/-- A data word can be read at its address. -/
theorem data_ok (E : Env L m R X G) {p : Nat} (hp : DataAt R p) (hd : d ≤ R.nst) :
    (AExpr.load (.lit p) "data" (dataIx m.dataBase p)).ok L (GS L R X ns K d) = true :=
  data_at E rfl (stat_lit p) hp hd

/-- **A scratch word that was written can be read** at an address whose value is known. -/
theorem stack_at (E : Env L m R X G) {i : Nat} {a : AExpr} (ha : a.ok L (GS L R X ns K d) = true)
    (hs : Holds K a (m.stack + 32 * i)) (hi : i < d) (hd : d ≤ R.nst) :
    (AExpr.load a "stack" i).ok L (GS L R X ns K d) = true :=
  load_at ha hs (by rw [Layout.addr, E.stack]) (by rw [E.stack]; exact Nat.lt_of_lt_of_le hi hd)
    (Scratch.has_stack hi)

/-- A scratch word that was written can be read at its address. -/
theorem stack_ok (E : Env L m R X G) {i a : Nat} (hi : i < d) (hd : d ≤ R.nst)
    (ha : a = m.stack + 32 * i) :
    (AExpr.load (.lit a) "stack" i).ok L (GS L R X ns K d) = true :=
  stack_at E rfl (ha ▸ stat_lit a) hi hd

/-- The accumulator can be read. -/
theorem numer_ok (E : Env L m R X G) :
    (AExpr.load (.lit m.numer) "numer" 0).ok L (GS L R X ns K d) = true :=
  load_at rfl (stat_lit _) (by rw [Layout.addr, E.numer]; rfl)
    (by rw [E.numer]; exact Nat.one_pos) (E.scratch.has_numer d)

/-! ### Stores -/

/-- **A store of any accepted expression**, at an address the check knows, into a region that code
    may write; `D'` is any set of slots that the write keeps or makes. -/
theorem Acc1.store_to {C : Ctx} {D D' : DSet} {r : RegionName}
    {i : Nat} {a e : AExpr} (ha : a.ok C.L (lb ns K D) = true)
    (hs : a.stat K = some (BitVec.ofNat 256 (C.L.addr r i))) (he : e.ok C.L (lb ns K D) = true)
    (hw : i < (C.L.region r).words) (hro : C.L.isRom r = false)
    (hD : DLe C.L D' (D.write C.L r i 1)) :
    Acc1 C fs (lb ns K D) (.store a r i e) (lb ns K D') :=
  Acc1.of_check ⟨⟨some { lb ns K D with D := D.write C.L r i 1 }, none⟩,
    by simp [ACode.check, ha, he, hs, slotOk, hw, hro], rfl,
    ⟨rfl, fun _ _ hx => hx, hD, .of_bot rfl rfl⟩⟩

/-- **`x := e`** for a name whose value is not known before nor after. -/
theorem Acc1.assign_keep {C : Ctx} {D : DSet} {x : String} {e : AExpr}
    (he : e.ok C.L (lb ns K D) = true) (hx : x ∈ ns) (hk : look K x = none)
    (hv : C.L.varFree x = true) : Acc1 C fs (lb ns K D) (.assign x e) (lb ns K D) :=
  Acc1.assign_low he hx hv (KLe.kset_fresh _ hk)

/-- A store into the accumulator keeps the state. -/
theorem numer_store (E : Env L m R X G) {e : AExpr} (he : e.ok L (GS L R X ns K d) = true) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.store (.lit m.numer) "numer" 0 e) (GS L R X ns K d) :=
  Acc1.store_to rfl (by rw [AExpr.stat, Layout.addr, E.numer]; rfl) he
    (by rw [E.numer]; exact Nat.one_pos) E.noRom.1 (E.scratch.renumer d)

/-- **A store into the next scratch word makes it meaningful**, at an address `a` that is known. -/
theorem stack_put (E : Env L m R X G) {a e : AExpr} (ha : a.ok L (GS L R X ns K d) = true)
    (hs : Holds K a (m.stack + 32 * d)) (he : e.ok L (GS L R X ns K d) = true) (hd : d < R.nst) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.store a "stack" d e) (GS L R X ns K (d + 1)) :=
  Acc1.store_to ha (by rw [hs, Layout.addr, E.stack]) he
    (by rw [E.stack]; exact hd) E.noRom.2 (E.scratch.spill d)

/-- A store into the next scratch word, at its address. -/
theorem stack_store (E : Env L m R X G) {e : AExpr} {a : Nat}
    (he : e.ok L (GS L R X ns K d) = true) (hd : d < R.nst) (ha : a = m.stack + 32 * d) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.store (.lit a) "stack" d e) (GS L R X ns K (d + 1)) :=
  stack_put E rfl (ha ▸ stat_lit a) he hd

/-- **A store into a scratch word that was written** keeps the state. -/
theorem stack_reput (E : Env L m R X G) {i : Nat} {a e : AExpr}
    (ha : a.ok L (GS L R X ns K d) = true) (hs : Holds K a (m.stack + 32 * i))
    (he : e.ok L (GS L R X ns K d) = true) (hi : i < d) (hd : d ≤ R.nst) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.store a "stack" i e) (GS L R X ns K d) :=
  Acc1.store_to ha (by rw [hs, Layout.addr, E.stack]) he
    (by rw [E.stack]; exact Nat.lt_of_lt_of_le hi hd) E.noRom.2 (E.scratch.restack hi)

/-- Forgetting scratch words. -/
theorem gs_le (E : Env L m R X G) {d' : Nat} (hd' : d' ≤ d) (hd : d ≤ R.nst) :
    SLe L (GS L R X ns K d') (GS L R X ns K d) :=
  ⟨rfl, fun _ _ hx => hx, E.scratch.le hd' hd, .of_bot rfl rfl⟩

/-! ### Declarations and blocks -/

/-- **`let x := e`** for a fresh name whose value is not kept. -/
theorem Acc1.letE_new {C : Ctx} {D : DSet} {x : String} {e : AExpr}
    (hS : Around G ns K) (he : e.ok C.L (lb ns K D) = true) (hx : x ∉ ns)
    (hv : C.L.varFree x = true) : Acc1 C fs (lb ns K D) (.letE x e) (lb (x :: ns) K D) :=
  Acc1.letE_low he hx hv (KLe.kset_fresh _ (hS.look_none hx))

/-- **Leaving a block that wrote scratch words**: the names it declared are dropped; the first
    `d''` words are kept. -/
theorem block_up (E : Env L m R X G) (hS : Around G ns K) {xs : List String}
    {K' : List (String × U256)} {d' d'' : Nat} {b : List ACode} (hd : d'' ≤ d')
    (hd' : d' ≤ R.nst) (hK : ∀ p ∈ K, look K' p.1 = some p.2)
    (hb : Acc (qC L F) fs (GS L R X ns K d) b (GS L R X (xs ++ ns) K' d')) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.block b) (GS L R X ns K d'') :=
  Acc1.block_to xs hb rfl rfl rfl rfl (fun p hp => ⟨(hS.keys p hp).1, hK p hp⟩)
    (E.scratch.le hd hd')

/-- **Leaving a block**: the names it declared are dropped, and the state around it is as before.
    The body may have written more scratch. -/
theorem Acc1.block_gs (E : Env L m R X G) (hS : Around G ns K) {xs : List String}
    {K' : List (String × U256)} {d' : Nat} {b : List ACode} (hd : d' ≤ R.nst) (hdd : d ≤ d')
    (hK : ∀ p ∈ K, look K' p.1 = some p.2)
    (hb : Acc (qC L F) fs (GS L R X ns K d) b (GS L R X (xs ++ ns) K' d')) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.block b) (GS L R X ns K d) := block_up E hS hdd hd hK hb

/-! ### The folds -/

/-- **One position of the `y` batch**: `A := A · y`. -/
theorem advance_ok (E : Env L m R X G) (hS : Around .horner ns K) :
    Acc1 (qC L F) fs (GS L R X ns K d) (advancePC m).toACode (GS L R X ns K d) := by
  refine numer_store E ?_
  have := numer_ok (ns := ns) (K := K) (d := d) E
  simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨⟨this, hS.hy rfl⟩, hS.hr⟩

/-- **The interpreter's fold into the accumulator**: `A := A · y`, `A := A + v`, for any accepted
    `v`. -/
theorem mainFold_ok (E : Env L m R X G) (hS : Around .horner ns K) {v : PExpr}
    (hv : v.toAExpr.ok L (GS L R X ns K d) = true) :
    Acc (qC L F) fs (GS L R X ns K d) (toACodeL (mainFoldPC m v)) (GS L R X ns K d) := by
  refine Acc.cons (advance_ok E hS) (Acc.cons (numer_store E ?_) (Acc.nil (SLe.refl _ _)))
  have := numer_ok (ns := ns) (K := K) (d := d) E
  simp only [PExpr.toAExpr, AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact ⟨⟨this, hv⟩, hS.hr⟩

/-- **The power of `y` for an identity can be read**, when the identity's number is one of the
    table's and the loop's variable has the value that the site says. -/
theorem weight_ok (E : Env L m R X G) {n : Nat} (W : Weights L m X n) {s : FoldSite}
    (hn : s.ix < n) (hl : ∀ i, s.loop = some i → i.1 ∈ ns ∧ Holds K (.var i.1) i.2)
    (hd : d ≤ R.nst) : (weightPX m n s).toAExpr.ok L (GS L R X ns K d) = true := by
  -- Strategy: the address is the first power's, minus 32 times the loop's variable; both are known,
  -- and the difference is the address of the power that the site names.
  have hb : ∀ x, x = n - 1 - s.ix → m.spow + 32 * x = L.addr "spow" (n - 1 - s.ix) := by
    rintro x rfl; rw [Layout.addr, W.spow.1]
  have hw := Nat.lt_of_lt_of_le (show n - 1 - s.ix < n by omega) W.spow.2
  have hp := W.has_pow E (show n - 1 - s.ix < n by omega) hd
  obtain ⟨b, l⟩ := s
  cases l with
  | none => exact load_at rfl (stat_lit _) (hb _ rfl) hw hp
  | some i =>
    obtain ⟨h1, h2⟩ := hl i rfl
    simp only [FoldSite.ix, Option.map_some, Option.getD_some] at hn
    refine load_at (ok_op2 rfl (ok_op2 rfl (ok_var h1)))
      (stat_sub (stat_lit (m.spow + 32 * (n - 1 - b))) (stat_shl5 h2) (by omega)) ?_ hw hp
    rw [← hb _ rfl]
    simp only [FoldSite.ix, Option.map_some, Option.getD_some]
    omega

/-- **A fold in a loop has the same text in every iteration.** -/
theorem fold_erase (m : MainMap) (G : Folding) (b : Nat) (x e : String) (v v' : Nat) :
    emitL (toACodeL (familyFoldPC m G ⟨b, some (x, v)⟩ e)) =
      emitL (toACodeL (familyFoldPC m G ⟨b, some (x, v')⟩ e)) := by cases G <;> rfl

/-- **The fold of an identity keeps the state**, for both ways to add up. Reading guide:
    * `s` is the identity's number, `v` the variable with its value.
    * Hypotheses: with the weighted sum, the identity's number is one of the table's (`hn`); in a
      loop, the check knows the value of the loop's variable (`hl`). -/
theorem familyFold_ok (E : Env L m R X G) (hS : Around G ns K) {s : FoldSite} {v : String}
    (hn : Folding.Has G (s.ix + 1)) (hl : ∀ i, s.loop = some i → i.1 ∈ ns ∧ Holds K (.var i.1) i.2)
    (hv : v ∈ ns) (hd : d ≤ R.nst) :
    Acc (qC L F) fs (GS L R X ns K d) (toACodeL (familyFoldPC m G s v)) (GS L R X ns K d) := by
  cases G with
  | horner => exact mainFold_ok E hS (ok_var hv)
  | weighted n =>
    refine Acc.cons (numer_store E ?_) (Acc.nil (SLe.refl _ _))
    exact ok_op3 (numer_ok E)
      (ok_op3 (weight_ok E (E.weights n rfl) (hn n rfl) hl hd) (ok_var hv) (ok_var hS.hr))
      (ok_var hS.hr)

end

end Midfall.Proofs.Coverage.Qvm
