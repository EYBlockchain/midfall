import Midfall.Proofs.Lowering.Sound

/-!
# Midfall.Proofs.Coverage.Mono: the check is monotone in the static state

## Purpose
The generic tool for coverage proofs for every loop count: **more information never turns acceptance
into rejection**. If the check accepts a statement from a static state `S`, it accepts it from every
state `S'` that knows at least as much (same names in scope, every value known in `S` known with the
same value in `S'`, every meaningful slot of `S` meaningful in `S'`, at least the flag information
of `S`), and its result from `S'` again knows at least as much as its result from `S`. This lets a
loop's static states be described by lower bounds (a family `T j` of simple states) instead of
exactly.

## Main definitions
* `OptLe`, `KLe`, `DLe`, `FLe`, `SLe`, `OLe`, `RLe`: "knows at least as much" on optional values,
  known values, meaningful-slot sets, flag information, static states, optional states (where
  `none`, "no run gets here", is the top) and check results.
* `Mono1`, `MonoL`: monotonicity of the check of one statement / of a list.

## Main statements
* `AExpr.stat_mono`, `AExpr.ok_mono`, `ioOk_mono`: expressions and call addresses.
* `isFlagE_mono`, `bodyS_mono`, `skipS_mono`, `FLe.join`, `FLe.call`: the flag discipline.
* `exitBlock_mono`, `joinO_mono`, `joinO_le_left/right`, `known_mono`, `ksetMany_mono`.
* `loopChk_mono`: the loop part, for any monotone body and post checks.
* `check_mono`, `checkL_mono`: **the check is monotone** (one statement / a list).

## Proof strategy
Structural recursion on `ACode`, one lemma per constructor, as for `sound`. Each case inverts the
check from `S` (`split at h`, `bindE_ok`), transfers each condition to `S'` (`ok_mono`, `stat_mono`,
`hS.ns`, and `FLe.clean` for the two constructs that need a clean state), and compares the results
with the order lemmas. The only case with a real argument is `ifNZ` when the condition becomes known
in `S'`: the result from `S` is a join, which is below either branch.

The flag order (`FLe`): a clean state is the most permissive (every variable is vacuously a flag in
it), so `S ≤ S'` requires `S'.clean ∨ (¬ S.clean ∧ S.flags ⊆ S'.flags)`.

## Assumptions
None.

## References
SPEC §5.8. Transcribed from prototype round 4b, `Proto/Code/Mono.lean`, extended to the flag fields
and to `keccak256`, `callRevert`, `callFlag`, `ret` (round 4a's constructs).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-! ### The orders -/

/-- `o'` knows at least what `o` knows: if `o` is a value, `o'` is the same value. -/
def OptLe (o o' : Option U256) : Prop := ∀ v, o = some v → o' = some v

/-- `K'` knows every value `K` knows (by lookup, so order and duplicates do not matter). -/
def KLe (K K' : List (String × U256)) : Prop := ∀ x v, look K x = some v → look K' x = some v

/-- Every slot meaningful in `D` is meaningful in `D'`. -/
def DLe (L : Layout) (D D' : DSet) : Prop := ∀ r i, D.has L r i = true → D'.has L r i = true

/-- `S'` permits at least what `S` permits on the flag side: `S'` is clean (no failure is untested;
    every variable is then vacuously a flag, and every flag-guarded operation is allowed), or
    neither is clean and every flag of `S` is a flag of `S'`. A clean `S` is only below a clean
    `S'`. -/
def FLe (S S' : SState) : Prop :=
  S'.clean = true ∨ (S.clean = false ∧ ∀ y ∈ S.flags, y ∈ S'.flags)

/-- **`S'` knows at least as much as `S`**: same scope, more known values, more meaningful slots,
    and at least the flag information (`FLe`). -/
structure SLe (L : Layout) (S S' : SState) : Prop where
  /-- Same names in scope. -/
  ns : S'.ns = S.ns
  /-- More known values. -/
  K  : KLe S.K S'.K
  /-- More meaningful slots. -/
  D  : DLe L S.D S'.D
  /-- At least the flag information. -/
  fl : FLe S S'

/-- Order on optional states: `none` ("no run reaches this exit") is above everything. -/
def OLe (L : Layout) : Option SState → Option SState → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => SLe L a b

/-- Order on check results, exit by exit. -/
def RLe (L : Layout) (R R' : CRes) : Prop := OLe L R.nx R'.nx ∧ OLe L R.lv R'.lv

/-- Reflexivity. -/
theorem KLe.refl (K : List (String × U256)) : KLe K K := fun _ _ h => h
/-- Transitivity. -/
theorem KLe.trans {A B C : List (String × U256)} (h1 : KLe A B) (h2 : KLe B C) : KLe A C :=
  fun x v h => h2 x v (h1 x v h)
/-- Reflexivity. -/
theorem DLe.refl (L : Layout) (D : DSet) : DLe L D D := fun _ _ h => h
/-- Transitivity. -/
theorem DLe.trans {L : Layout} {A B C : DSet} (h1 : DLe L A B) (h2 : DLe L B C) : DLe L A C :=
  fun r i h => h2 r i (h1 r i h)
/-- Reflexivity. -/
theorem FLe.refl (S : SState) : FLe S S := by
  cases h : S.clean
  · exact Or.inr ⟨h, fun _ hy => hy⟩
  · exact Or.inl h
/-- Transitivity. -/
theorem FLe.trans {A B C : SState} (h1 : FLe A B) (h2 : FLe B C) : FLe A C := by
  rcases h2 with h2 | ⟨h2c, h2f⟩
  · exact Or.inl h2
  · rcases h1 with h1 | ⟨h1c, h1f⟩
    · rw [h1] at h2c; cases h2c
    · exact Or.inr ⟨h1c, fun y hy => h2f y (h1f y hy)⟩
/-- A state above a clean one is clean. -/
theorem FLe.clean {S S' : SState} (h : FLe S S') (hc : S.clean = true) : S'.clean = true := by
  rcases h with h | ⟨h1, _⟩
  · exact h
  · rw [hc] at h1; cases h1
/-- `FLe` reads only `clean` and `flags`. -/
theorem FLe.congr {S S' T T' : SState} (h : FLe S S') (h1 : T.clean = S.clean)
    (h2 : T.flags = S.flags) (h3 : T'.clean = S'.clean) (h4 : T'.flags = S'.flags) : FLe T T' := by
  unfold FLe at h ⊢
  rw [h1, h2, h3, h4]; exact h
/-- Reflexivity. -/
theorem SLe.refl (L : Layout) (S : SState) : SLe L S S :=
  ⟨rfl, KLe.refl _, DLe.refl _ _, FLe.refl _⟩
/-- Transitivity. -/
theorem SLe.trans {L : Layout} {A B C : SState} (h1 : SLe L A B) (h2 : SLe L B C) : SLe L A C :=
  ⟨h2.ns.trans h1.ns, h1.K.trans h2.K, h1.D.trans h2.D, h1.fl.trans h2.fl⟩
/-- `OLe` between present states is `SLe`. -/
theorem OLe.of_sle {L : Layout} {a b : SState} (h : SLe L a b) : OLe L (some a) (some b) := h
/-- Anything is below `none`. -/
theorem OLe.top (L : Layout) (o : Option SState) : OLe L o none := by cases o <;> trivial
/-- Reflexivity. -/
theorem OLe.refl (L : Layout) : ∀ o, OLe L o o
  | none => trivial
  | some a => SLe.refl L a
/-- Only `none` is above `none`. -/
theorem OLe.of_none {L : Layout} {o : Option SState} (h : OLe L none o) : o = none := by
  cases o with
  | none => rfl
  | some _ => exact h.elim
/-- Transitivity. -/
theorem OLe.trans {L : Layout} : ∀ {a b c : Option SState}, OLe L a b → OLe L b c → OLe L a c
  | _, _, none, _, _ => trivial
  | none, none, some _, _, h => h
  | none, some _, some _, h, _ => h.elim
  | some _, none, some _, _, h => h.elim
  | some _, some _, some _, h1, h2 => SLe.trans h1 h2
/-- Reflexivity. -/
theorem RLe.refl (L : Layout) (R : CRes) : RLe L R R := ⟨OLe.refl L _, OLe.refl L _⟩

/-! ### Expressions -/

/-- **Static values are monotone**: a value known from `K` is known from `K' ⊒ K`. -/
theorem AExpr.stat_mono {K K' : List (String × U256)} (h : KLe K K') :
    ∀ (e : AExpr) (v : U256), e.stat K = some v → e.stat K' = some v := by
  -- Strategy: (1) induction on the expression;
  -- (2) a variable reads `look`, which `KLe` transfers; operators combine the parts' values.
  intro e
  induction e with
  | lit c => intro v hv; exact hv
  | var x => intro v hv; exact h x v hv
  | load => intro v hv; cases hv
  | cd => intro v hv; cases hv
  | keccak => intro v hv; cases hv
  | ext => intro v hv; cases hv
  | cdsize => intro v hv; cases hv
  | rom => intro v hv; exact hv
  | op1 o a iha =>
      intro v hv
      simp only [AExpr.stat] at hv ⊢
      split at hv
      · rename_i u hu; rw [iha u hu]; exact hv
      · cases hv
  | op2 o a b iha ihb =>
      intro v hv
      simp only [AExpr.stat] at hv ⊢
      split at hv
      · rename_i u w hu hw; rw [iha u hu, ihb w hw]; exact hv
      · cases hv
  | op3 o a b n iha ihb ihn =>
      intro v hv
      simp only [AExpr.stat] at hv ⊢
      split at hv
      · rename_i u w m hu hw hm; rw [iha u hu, ihb w hw, ihn m hm]; exact hv
      · cases hv

/-- **A read-only load checked under `D` is checked under more meaningful slots.** -/
theorem romOk_mono {L : Layout} {D D' : DSet} (h : DLe L D D') {p : U256} {o : RomOp} {w : Nat}
    (hr : romOk L D p o w = true) : romOk L D' p o w = true := by
  unfold romOk at hr ⊢
  split at hr
  · cases hr
  · simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨⟨⟨hr.1.1.1, h _ _ hr.1.1.2⟩, h _ _ hr.1.2⟩, hr.2⟩

/-- **A table read checked under `D` is checked under more meaningful slots.** -/
theorem tabOk_mono {L : Layout} {D D' : DSet} (h : DLe L D D') {p : U256} {o : RomOp} {w : Nat}
    (hr : tabOk L D p o w = true) : tabOk L D' p o w = true := by
  simp only [tabOk, Bool.and_eq_true, List.any_eq_true] at hr ⊢
  obtain ⟨ho, t, ht, hv, hd⟩ := hr
  exact ⟨ho, t, ht, hv, h _ _ hd⟩

/-- **The store check is monotone**: with more known values, a store into a word of its region
    that is ordinary, or the table's own value, stays one. Stated on the negated test, the form
    in which `ACode.check` uses it. -/
theorem fits_mono {L : Layout} {K K' : List (String × U256)} (h : KLe K K') {r : RegionName}
    {i : Nat} {e : AExpr}
    (hs : ¬ (!(slotOk L r i && (!L.isRom r || e.fits L K r i))) = true) :
    ¬ (!(slotOk L r i && (!L.isRom r || e.fits L K' r i))) = true := by
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢
  refine ⟨hs.1, hs.2.imp id fun hf => ?_⟩
  simp only [AExpr.fits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hf ⊢
  refine ⟨hf.1, fun t ht => (hf.2 t ht).imp id fun hv => ?_⟩
  split at hv
  · exact decide_eq_true (AExpr.stat_mono h e _ (of_decide_eq_true hv))
  · rfl

/-- **The expression check is monotone.** -/
theorem AExpr.ok_mono {L : Layout} {S S' : SState} (h : SLe L S S') :
    ∀ e : AExpr, e.ok L S = true → e.ok L S' = true := by
  -- Strategy: (1) induction on the expression;
  -- (2) each annotated read needs its address statically known (`stat_mono`) and its slots
  -- meaningful (`h.D`); the rest is the parts' checks.
  intro e
  induction e with
  | lit => intro _; rfl
  | var x => intro hx; simpa [AExpr.ok, h.ns] using hx
  | load a r i iha =>
      intro hx
      simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      exact ⟨⟨⟨iha hx.1.1.1, AExpr.stat_mono h.K _ _ hx.1.1.2⟩, hx.1.2⟩, h.D r i hx.2⟩
  | cd a iha => intro hx; exact iha hx
  | op1 o a iha => intro hx; exact iha hx
  | op2 o a b iha ihb =>
      intro hx
      simp only [AExpr.ok, Bool.and_eq_true] at hx ⊢
      exact ⟨iha hx.1, ihb hx.2⟩
  | op3 o a b n iha ihb ihn =>
      intro hx
      simp only [AExpr.ok, Bool.and_eq_true] at hx ⊢
      exact ⟨⟨iha hx.1.1, ihb hx.1.2⟩, ihn hx.2⟩
  | keccak a n r i w iha ihn =>
      intro hx
      simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx ⊢
      exact ⟨⟨⟨⟨⟨iha hx.1.1.1.1.1, ihn hx.1.1.1.1.2⟩, AExpr.stat_mono h.K _ _ hx.1.1.1.2⟩,
        AExpr.stat_mono h.K _ _ hx.1.1.2⟩, hx.1.2⟩, fun j hj => h.D _ _ (hx.2 j hj)⟩
  | rom o a w iha =>
      intro hx
      simp only [AExpr.ok, Bool.and_eq_true] at hx ⊢
      refine ⟨iha hx.1, ?_⟩
      have h2 := hx.2
      split at h2
      · rename_i p hp
        rw [AExpr.stat_mono h.K _ _ hp]
        rw [Bool.or_eq_true] at h2 ⊢
        exact h2.imp (romOk_mono h.D) (tabOk_mono h.D)
      · cases h2
  | ext o a iha => intro hx; exact iha hx
  | cdsize => intro _; rfl

/-! ### Slot sets, read by membership -/

/-- Writing the same run keeps the order. -/
theorem DLe.write {L : Layout} {D D' : DSet} (h : DLe L D D') (r₀ : RegionName) (i₀ w : Nat) :
    DLe L (D.write L r₀ i₀ w) (D'.write L r₀ i₀ w) := by
  intro r i hi
  rw [DSet.has_write] at hi ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hi ⊢
  rcases hi with hi | ⟨h1, h2⟩
  · exact Or.inl hi
  · exact Or.inr ⟨h r i h1, h2⟩

/-- Joins are monotone. -/
theorem DLe.join {L : Layout} {A A' B B' : DSet} (ha : DLe L A A') (hb : DLe L B B') :
    DLe L (A.join B) (A'.join B') := by
  intro r i hi
  rw [DSet.has_join] at hi ⊢
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨ha r i hi.1, hb r i hi.2⟩

/-! ### Known values -/

/-- Lookup in a list filtered by a predicate that keeps the looked-up entry. -/
theorem look_filter_keep (K : List (String × U256)) (q : String × U256 → Bool) (x : String)
    (v : U256) (h : look K x = some v) (hq : q (x, v) = true) : look (K.filter q) x = some v := by
  induction K with
  | nil => simp [look] at h
  | cons p K ih =>
      obtain ⟨y, w⟩ := p
      rw [look_cons] at h
      by_cases hy : y = x
      · subst hy
        simp only [ite_true, Option.some.injEq] at h
        subst h
        simp only [List.filter_cons, hq, ite_true, look_cons]
      · simp only [hy, ite_false] at h
        simp only [List.filter_cons]
        split
        · rw [look_cons, ite_eq_right hy]; exact ih h
        · exact ih h

/-- **Lookup in a join of known values.** -/
theorem look_kjoin_iff {K1 K2 : List (String × U256)} {x : String} {v : U256} :
    look (kjoin K1 K2) x = some v ↔ look K1 x = some v ∧ look K2 x = some v := by
  constructor
  · exact look_kjoin
  · intro h
    exact look_filter_keep K1 _ x v h.1 (by simp [h.1, h.2])

/-- `kset` is monotone in the list and in the value recorded. -/
theorem kset_mono {K K' : List (String × U256)} (h : KLe K K') (x : String)
    {o o' : Option U256} (ho : OptLe o o') : KLe (kset K x o) (kset K' x o') := by
  intro y v hy
  rw [look_kset] at hy ⊢
  split at hy
  · rename_i hxy; rw [ite_eq_left hxy]; exact ho v hy
  · rename_i hxy; rw [ite_eq_right hxy]; exact h y v hy

/-- Restricting known values to a set of names is monotone. -/
theorem KLe.filter_names {K K' : List (String × U256)} (h : KLe K K') (ns : List String) :
    KLe (K.filter fun p => decide (p.1 ∈ ns)) (K'.filter fun p => decide (p.1 ∈ ns)) := by
  intro x v hx
  rw [look_filter_names] at hx ⊢
  split at hx
  · rename_i hm; rw [ite_eq_left hm]; exact h x v hx
  · cases hx

/-- Restricting known values by a predicate on names is monotone. -/
theorem KLe.filter_pred {K K' : List (String × U256)} (h : KLe K K') (q : String → Bool) :
    KLe (K.filter fun p => q p.1) (K'.filter fun p => q p.1) := by
  intro x v hx
  rw [look_filter_pred] at hx ⊢
  split at hx
  · rename_i hm; rw [ite_eq_left hm]; exact h x v hx
  · cases hx

/-- `kjoin` is monotone in both arguments. -/
theorem KLe.kjoin {A A' B B' : List (String × U256)} (ha : KLe A A') (hb : KLe B B') :
    KLe (kjoin A B) (kjoin A' B') := by
  intro x v hx
  rw [look_kjoin_iff] at hx ⊢
  exact ⟨ha x v hx.1, hb x v hx.2⟩

/-- A name outside `xs` is not known by `known (xs.zip os)`. -/
theorem look_known_not_mem {x : String} :
    ∀ (xs : List String) (os : List (Option U256)), x ∉ xs → look (known (xs.zip os)) x = none := by
  intro xs
  induction xs with
  | nil => intro os _; rfl
  | cons y xs ih =>
      intro os hx
      simp only [List.mem_cons, not_or] at hx
      cases os with
      | nil => rfl
      | cons o os =>
          cases o with
          | none => exact ih os hx.2
          | some v =>
              show look ((y, v) :: known (xs.zip os)) x = none
              rw [look_cons, ite_eq_right (Ne.symm hx.1)]; exact ih os hx.2

/-- **`known` is monotone** in the recorded values, for names without duplicates that the tail `T`
    does not know. The two side conditions are what the check establishes before using `known`
    (`(params ++ rets).Nodup`; the tail is the results' zeros, or the old known values with the
    declared names removed). -/
theorem known_mono {α : Type} (f f' : α → Option U256) (hf : ∀ a v, f a = some v → f' a = some v) :
    ∀ (xs : List String) (ys : List α) (T T' : List (String × U256)), xs.Nodup →
      (∀ x ∈ xs, look T x = none) → KLe T T' →
      KLe (known (xs.zip (ys.map f)) ++ T) (known (xs.zip (ys.map f')) ++ T') := by
  -- Strategy: (1) induction on the parameter list;
  -- (2) each known parameter keeps its value; an unknown one is absent on the left, so any value
  -- on the right is allowed; the tail is the induction hypothesis.
  intro xs
  induction xs with
  | nil => intro ys T T' _ _ hT; exact hT
  | cons x xs ih =>
      intro ys T T' hnd hTx hT
      simp only [List.nodup_cons] at hnd
      cases ys with
      | nil => exact hT
      | cons a ys =>
          have ih' := ih ys T T' hnd.2 (fun z hz => hTx z (List.mem_cons_of_mem _ hz)) hT
          intro y v hy
          simp only [List.map_cons, List.zip_cons_cons] at hy ⊢
          cases hfa : f a with
          | some w =>
              rw [hf a w hfa]
              rw [hfa] at hy
              show look ((x, w) :: (known (xs.zip (ys.map f')) ++ T')) y = some v
              change look ((x, w) :: (known (xs.zip (ys.map f)) ++ T)) y = some v at hy
              rw [look_cons] at hy ⊢
              split at hy
              · rename_i hxy; rw [ite_eq_left hxy]; exact hy
              · rename_i hxy; rw [ite_eq_right hxy]; exact ih' y v hy
          | none =>
              rw [hfa] at hy
              change look (known (xs.zip (ys.map f)) ++ T) y = some v at hy
              by_cases hxy : x = y
              · subst hxy
                rw [look_append_none (look_known_not_mem xs _ hnd.1), hTx x (by simp)] at hy
                cases hy
              · have h2 := ih' y v hy
                cases hfa' : f' a with
                | none => exact h2
                | some w =>
                    show look ((x, w) :: (known (xs.zip (ys.map f')) ++ T')) y = some v
                    rw [look_cons, ite_eq_right hxy]; exact h2

/-- `ksetMany` is monotone in the list and in the recorded values. -/
theorem ksetMany_mono {α : Type} (f f' : α → Option U256) (hf : ∀ a v,
    f a = some v → f' a = some v) :
    ∀ (xs : List String) (ys : List α) (K K' : List (String × U256)), KLe K K' →
      KLe (ksetMany K xs (ys.map f)) (ksetMany K' xs (ys.map f')) := by
  intro xs
  induction xs with
  | nil => intro ys K K' h; cases ys <;> exact h
  | cons x xs ih =>
      intro ys K K' h
      cases ys with
      | nil => exact h
      | cons a ys => exact ih ys _ _ (kset_mono h x (hf a))

/-! ### Flags -/

/-- A flag expression under fewer flags is one under more. -/
theorem isFlagE_mono {S S' : SState} (h : ∀ y ∈ S.flags, y ∈ S'.flags) :
    ∀ e : AExpr, isFlagE S e = true → isFlagE S' e = true := by
  intro e
  induction e with
  | lit c => intro he; cases c <;> simp_all [isFlagE]
  | var y => intro he; simp only [isFlagE, decide_eq_true_eq] at he ⊢; exact h y he
  | op2 o a b iha ihb =>
      intro he
      cases o <;> simp only [isFlagE, Bool.or_eq_true] at he ⊢
      all_goals first | exact absurd he Bool.false_ne_true | skip
      rcases he with he | he
      · exact Or.inl (iha he)
      · exact Or.inr (ihb he)
  | load | cd | op1 | op3 | keccak | rom | ext | cdsize => intro he; simp [isFlagE] at he

/-- `skipClean` under fewer flags implies it under more. -/
theorem skipClean_mono {S S' : SState} (h : ∀ y ∈ S.flags, y ∈ S'.flags) (c : AExpr)
    (hc : skipClean S c = true) : skipClean S' c = true := by
  unfold skipClean at hc ⊢
  split at hc
  · exact isFlagE_mono h _ hc
  · cases hc

/-- `setFlag` is monotone in the flags and in whether the value is a flag expression. -/
theorem setFlag_mono {S S' : SState} {x : String} {c c' : Bool}
    (h : ∀ y ∈ S.flags, y ∈ S'.flags) (hc : c = true → c' = true) :
    ∀ y ∈ setFlag S x c, y ∈ setFlag S' x c' := by
  intro y hy
  unfold setFlag at hy ⊢
  have hf : ∀ y, y ∈ S.flags.filter (fun z => decide (z ≠ x)) →
      y ∈ S'.flags.filter (fun z => decide (z ≠ x)) := by
    intro y hy
    simp only [List.mem_filter] at hy ⊢
    exact ⟨h y hy.1, hy.2⟩
  cases c with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hy
      split
      · exact List.mem_cons_of_mem _ (hf y hy)
      · exact hf y hy
  | true =>
      rw [hc rfl]
      simp only [↓reduceIte, List.mem_cons] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (hf y hy)

/-- The flag order after an assignment of `e` to `x` (`let` or `:=`). -/
theorem FLe.setFlag {S S' T T' : SState} {x : String} {e : AExpr} (h : FLe S S')
    (hT : T.clean = S.clean ∧ T.flags = setFlag S x (isFlagE S e))
    (hT' : T'.clean = S'.clean ∧ T'.flags = setFlag S' x (isFlagE S' e)) : FLe T T' := by
  rcases h with h | ⟨hc, hf⟩
  · exact Or.inl (hT'.1.trans h)
  · refine Or.inr ⟨hT.1.trans hc, fun y hy => ?_⟩
    rw [hT.2] at hy; rw [hT'.2]
    exact setFlag_mono hf (isFlagE_mono hf e) y hy

/-- The flag order after restricting the flags by a predicate (leaving a scope). -/
theorem FLe.filter {S S' T T' : SState} (q : String → Bool) (h : FLe S S')
    (hT : T.clean = S.clean ∧ T.flags = S.flags.filter q)
    (hT' : T'.clean = S'.clean ∧ T'.flags = S'.flags.filter q) : FLe T T' := by
  rcases h with h | ⟨hc, hf⟩
  · exact Or.inl (hT'.1.trans h)
  · refine Or.inr ⟨hT.1.trans hc, fun y hy => ?_⟩
    rw [hT.2] at hy; rw [hT'.2]
    simp only [List.mem_filter] at hy ⊢
    exact ⟨hf y hy.1, hy.2⟩

/-- Membership in the joined flags, when the two sides are not both clean: a flag on each side that
    is not clean. -/
theorem mem_fjoin {A B : SState} {y : String} (h : ¬ (A.clean = true ∧ B.clean = true)) :
    y ∈ fjoin A B ↔ (A.clean = true ∨ y ∈ A.flags) ∧ (B.clean = true ∨ y ∈ B.flags) := by
  unfold fjoin
  cases ha : A.clean <;> cases hb : B.clean <;> simp_all

/-- The flag order of a join is below its left side. -/
theorem FLe.join_left {A B J : SState} (hJ : J.clean = (A.clean && B.clean) ∧ J.flags = fjoin A B) :
    FLe J A := by
  cases ha : A.clean
  · refine Or.inr ⟨by rw [hJ.1, ha]; rfl, fun y hy => ?_⟩
    rw [hJ.2, mem_fjoin (by simp [ha])] at hy
    rcases hy.1 with h | h
    · rw [ha] at h; cases h
    · exact h
  · exact Or.inl ha

/-- The flag order of a join is below its right side. -/
theorem FLe.join_right {A B J : SState} (hJ : J.clean = (A.clean && B.clean) ∧ J.flags = fjoin A B)
    :
    FLe J B := by
  cases hb : B.clean
  · refine Or.inr ⟨by rw [hJ.1, hb]; simp, fun y hy => ?_⟩
    rw [hJ.2, mem_fjoin (by simp [hb])] at hy
    rcases hy.2 with h | h
    · rw [hb] at h; cases h
    · exact h
  · exact Or.inl hb

/-- Joins are monotone in the flag order. -/
theorem FLe.join {A A' B B' J J' : SState} (ha : FLe A A') (hb : FLe B B')
    (hJ : J.clean = (A.clean && B.clean) ∧ J.flags = fjoin A B)
    (hJ' : J'.clean = (A'.clean && B'.clean) ∧ J'.flags = fjoin A' B') : FLe J J' := by
  -- Strategy: (1) if the join from the primed sides is clean, done;
  -- (2) otherwise neither primed side is clean together, hence (by the order) neither unprimed
  -- side is, and a flag of the left join is a flag of each unclean side, transferred side by side.
  cases hc' : J'.clean
  · rw [hJ'.1] at hc'
    have hn' : ¬ (A'.clean = true ∧ B'.clean = true) := by
      intro h; rw [h.1, h.2] at hc'; cases hc'
    have hside : ∀ {X X' : SState}, FLe X X' → X'.clean = false → X.clean = false :=
      fun hx hx' => by rcases hx with hx | ⟨hx, _⟩ <;> simp_all
    have hn : ¬ (A.clean = true ∧ B.clean = true) := by
      intro h
      cases ha' : A'.clean
      · rw [hside ha ha'] at h; exact Bool.false_ne_true h.1
      · cases hb' : B'.clean
        · rw [hside hb hb'] at h; exact Bool.false_ne_true h.2
        · exact hn' ⟨ha', hb'⟩
    refine Or.inr ⟨?_, fun y hy => ?_⟩
    · rw [hJ.1]
      cases hA : A.clean <;> cases hB : B.clean <;> simp_all
    · rw [hJ.2, mem_fjoin hn] at hy
      rw [hJ'.2, mem_fjoin hn']
      have side : ∀ {X X' : SState}, FLe X X' → (X.clean = true ∨ y ∈ X.flags) →
          (X'.clean = true ∨ y ∈ X'.flags) := by
        intro X X' hx hy
        rcases hx with hx | ⟨hx1, hx2⟩
        · exact Or.inl hx
        · rcases hy with hy | hy
          · rw [hx1] at hy; cases hy
          · exact Or.inr (hx2 y hy)
      exact ⟨side ha hy.1, side hb hy.2⟩
  · exact Or.inl hc'

/-- `bodyS` is monotone. -/
theorem bodyS_mono {L : Layout} {S S' : SState} (h : SLe L S S') (c : AExpr) :
    SLe L (bodyS S c) (bodyS S' c) := by
  have hK : ∀ T : SState, (bodyS T c).K = T.K := fun T => by unfold bodyS; split <;> rfl
  have hD : ∀ T : SState, (bodyS T c).D = T.D := fun T => by unfold bodyS; split <;> rfl
  refine ⟨by rw [bodyS_ns, bodyS_ns, h.ns], by rw [hK, hK]; exact h.K, by rw [hD, hD]; exact h.D,
      ?_⟩
  rcases h.fl with hc | ⟨hc, hf⟩
  · refine Or.inl ?_
    unfold bodyS; split <;> simp [hc]
  · by_cases hb : isFlagE S c = true
    · refine Or.inl ?_
      unfold bodyS; rw [ite_eq_left (isFlagE_mono hf c hb)]
    · have e1 : bodyS S c = S := by unfold bodyS; rw [ite_eq_right hb]
      rw [e1]
      by_cases hb' : isFlagE S' c = true
      · refine Or.inl ?_; unfold bodyS; rw [ite_eq_left hb']
      · have e2 : bodyS S' c = S' := by unfold bodyS; rw [ite_eq_right hb']
        rw [e2]; exact Or.inr ⟨hc, hf⟩

/-- `skipS` is monotone. -/
theorem skipS_mono {L : Layout} {S S' : SState} (h : SLe L S S') (c : AExpr) :
    SLe L (skipS S c) (skipS S' c) := by
  have hK : ∀ T : SState, (skipS T c).K = T.K := fun T => by unfold skipS; split <;> rfl
  have hD : ∀ T : SState, (skipS T c).D = T.D := fun T => by unfold skipS; split <;> rfl
  refine ⟨by rw [skipS_ns, skipS_ns, h.ns], by rw [hK, hK]; exact h.K, by rw [hD, hD]; exact h.D,
      ?_⟩
  rcases h.fl with hc | ⟨hc, hf⟩
  · refine Or.inl ?_
    unfold skipS; split <;> simp [hc]
  · by_cases hb : skipClean S c = true
    · refine Or.inl ?_
      unfold skipS; rw [ite_eq_left (skipClean_mono hf c hb)]
    · have e1 : skipS S c = S := by unfold skipS; rw [ite_eq_right hb]
      rw [e1]
      by_cases hb' : skipClean S' c = true
      · refine Or.inl ?_; unfold skipS; rw [ite_eq_left hb']
      · have e2 : skipS S' c = S' := by unfold skipS; rw [ite_eq_right hb']
        rw [e2]; exact Or.inr ⟨hc, hf⟩

/-- The receiving variable of a flagged result, under more flags at the helper's exit. -/
theorem retFlags_mono {Sr Sr' : SState} (h : ∀ y ∈ Sr.flags, y ∈ Sr'.flags)
    (rets srets : List String) : ∀ y ∈ retFlags Sr rets srets, y ∈ retFlags Sr' rets srets := by
  intro y hy
  unfold retFlags at hy ⊢
  split at hy
  · rename_i r q
    split at hy
    · rename_i hq
      rw [ite_eq_left (h q hq)]; exact hy
    · cases hy
  · cases hy

/-- The parameters flagged by `paramFlags`, under more flags. -/
theorem paramFlags_mono {S S' : SState} (h : ∀ y ∈ S.flags, y ∈ S'.flags) :
    ∀ (ps : List String) (as : List AExpr) y, y ∈ paramFlags S ps as → y ∈ paramFlags S' ps as := by
  intro ps
  induction ps with
  | nil => intro as y hy; cases as <;> simp [paramFlags] at hy
  | cons p ps ih =>
      intro as y hy
      cases as with
      | nil => simp [paramFlags] at hy
      | cons a as =>
          simp only [paramFlags, List.mem_append] at hy ⊢
          rcases hy with hy | hy
          · refine Or.inl ?_
            split at hy
            · rw [ite_eq_left (isFlagE_mono h a (by assumption))]; exact hy
            · cases hy
          · exact Or.inr (ih as y hy)

/-- The flag order of the states after a helper call (`callClean`, `callFlags`). -/
theorem FLe.call {S S' Sr Sr' T T' : SState} (inst : List ACode) (rets srets : List String)
    (h : FLe S S') (hr : FLe Sr Sr')
    (hT : T.clean = callClean inst S Sr ∧ T.flags = callFlags inst S Sr rets srets)
    (hT' : T'.clean = callClean inst S' Sr' ∧ T'.flags = callFlags inst S' Sr' rets srets) :
    FLe T T' := by
  -- Strategy: case on `noFlagL inst`; if the state after is not clean from `S'`, neither the
  -- caller nor the helper's exit is clean from `S'`, hence from `S`, and the flags compare part
  -- by part.
  cases hc' : T'.clean
  · rw [hT'.1] at hc'
    unfold callClean at hc' hT hT'
    unfold callFlags at hT hT'
    split at hc'
    · rename_i hn
      simp only [hn, ↓reduceIte] at hT hT'
      simp only [Bool.or_eq_false_iff] at hc'
      rcases h with h | ⟨h1, h2⟩
      · rw [h] at hc'; cases hc'.1
      rcases hr with hr | ⟨hr1, hr2⟩
      · rw [hr] at hc'; cases hc'.2
      refine Or.inr ⟨by rw [hT.1, h1, hr1]; rfl, fun y hy => ?_⟩
      rw [hT.2] at hy; rw [hT'.2]
      simp only [List.mem_append, List.mem_filter] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl (retFlags_mono hr2 rets srets y hy)
      · exact Or.inr ⟨h2 y hy.1, hy.2⟩
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hT hT'
      rcases hr with hr | ⟨hr1, hr2⟩
      · rw [hr] at hc'; cases hc'
      refine Or.inr ⟨by rw [hT.1, hr1], fun y hy => ?_⟩
      rw [hT.2] at hy; rw [hT'.2]
      exact retFlags_mono hr2 rets srets y hy
  · exact Or.inl hc'

/-! ### Joins, scope exits, binds -/

/-- A join is below its left side. -/
theorem joinS_le_left {L : Layout} {A B J : SState} (h : joinS L A B = .ok J) : SLe L J A := by
  simp only [joinS] at h
  split at h
  · cases h
    exact ⟨rfl, fun x v hx => (look_kjoin hx).1, fun r i hi => DSet.has_join_left hi,
      FLe.join_left ⟨rfl, rfl⟩⟩
  · exact absurd h fail_ne

/-- A join is below its right side. -/
theorem joinS_le_right {L : Layout} {A B J : SState} (h : joinS L A B = .ok J) : SLe L J B := by
  simp only [joinS] at h
  split at h
  · rename_i hns
    cases h
    exact ⟨hns.symm, fun x v hx => (look_kjoin hx).2, fun r i hi => DSet.has_join_right hi,
      FLe.join_right ⟨rfl, rfl⟩⟩
  · exact absurd h fail_ne

/-- Joins are monotone. -/
theorem joinS_mono {L : Layout} {A A' B B' J : SState} (h : joinS L A B = .ok J) (ha : SLe L A A')
    (hb : SLe L B B') : ∃ J', joinS L A' B' = .ok J' ∧ SLe L J J' := by
  simp only [joinS] at h ⊢
  split at h
  · rename_i hns
    cases h
    rw [ite_eq_left (by rw [ha.ns, hb.ns, hns])]
    exact ⟨_, rfl, ha.ns, ha.K.kjoin hb.K, ha.D.join hb.D,
      FLe.join ha.fl hb.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩
  · exact absurd h fail_ne

/-- A join of optional states is below its left side. -/
theorem joinO_le_left {L : Layout} {a b o : Option SState} (h : joinO L a b = .ok o) : OLe L o a :=
    by
  cases a with
  | none => exact OLe.top L o
  | some A =>
      cases b with
      | none => cases h; exact OLe.refl L _
      | some B =>
          simp only [joinO] at h
          cases hj : joinS L A B with
          | error e => rw [hj] at h; cases h
          | ok J => rw [hj] at h; cases h; exact joinS_le_left hj

/-- A join of optional states is below its right side. -/
theorem joinO_le_right {L : Layout} {a b o : Option SState} (h : joinO L a b = .ok o) : OLe L o
    b := by
  cases b with
  | none => exact OLe.top L o
  | some B =>
      cases a with
      | none => cases h; exact OLe.refl L _
      | some A =>
          simp only [joinO] at h
          cases hj : joinS L A B with
          | error e => rw [hj] at h; cases h
          | ok J => rw [hj] at h; cases h; exact joinS_le_right hj

/-- Joins of optional states are monotone. -/
theorem joinO_mono {L : Layout} {a a' b b' o : Option SState} (h : joinO L a b = .ok o)
    (ha : OLe L a a') (hb : OLe L b b') : ∃ o', joinO L a' b' = .ok o' ∧ OLe L o o' := by
  -- Strategy: (1) case on which sides are `none` (no run gets there: the top);
  -- (2) two present sides: `joinS_mono`.
  cases a with
  | none =>
      rw [OLe.of_none ha]
      cases h
      exact ⟨b', rfl, hb⟩
  | some A =>
      cases b with
      | none =>
          rw [OLe.of_none hb]
          cases h
          cases a' with
          | none => exact ⟨none, rfl, trivial⟩
          | some A' => exact ⟨some A', rfl, ha⟩
      | some B =>
          simp only [joinO] at h
          cases hj : joinS L A B with
          | error e => rw [hj] at h; cases h
          | ok J =>
              rw [hj] at h; cases h
              cases a' with
              | none =>
                  cases b' with
                  | none => exact ⟨none, rfl, trivial⟩
                  | some B' => exact ⟨some B', rfl, (joinS_le_right hj).trans hb⟩
              | some A' =>
                  cases b' with
                  | none => exact ⟨some A', rfl, (joinS_le_left hj).trans ha⟩
                  | some B' =>
                      obtain ⟨J', hj', hle⟩ := joinS_mono hj ha hb
                      exact ⟨some J', by simp only [joinO, hj']; rfl, hle⟩

/-- Leaving a scope is monotone. -/
theorem exitTo_mono {L : Layout} {ns : List String} {S1 S1' S2 : SState}
    (h : exitTo ns S1 = .ok S2) (hS : SLe L S1 S1') : ∃ S2',
        exitTo ns S1' = .ok S2' ∧ SLe L S2 S2' := by
  simp only [exitTo] at h ⊢
  split at h
  · rename_i hd
    cases h
    rw [ite_eq_left (by rw [hS.ns]; exact hd)]
    exact ⟨_, rfl, rfl, hS.K.filter_names ns, hS.D,
      FLe.filter _ hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩
  · exact absurd h fail_ne

/-- Leaving a block is monotone. -/
theorem exitBlock_mono {L : Layout} {ns : List String} {R R' Q : CRes}
    (h : exitBlock ns R = .ok Q) (hR : RLe L R R') : ∃ Q',
        exitBlock ns R' = .ok Q' ∧ RLe L Q Q' := by
  -- Strategy: (1) no normal exit on the left: the right's is below the top;
  -- (2) otherwise `exitTo_mono` on the normal exit; the leave exit is passed through.
  obtain ⟨hn, hl⟩ := hR
  simp only [exitBlock] at h ⊢
  cases hx : R.nx with
  | none =>
      rw [hx] at h hn
      cases h
      rw [OLe.of_none hn]
      exact ⟨_, rfl, trivial, hl⟩
  | some S1 =>
      rw [hx] at h hn
      dsimp only at h
      cases hy : exitTo ns S1 with
      | error e => rw [hy] at h; cases h
      | ok S2 =>
          rw [hy] at h; cases h
          cases hx' : R'.nx with
          | none => exact ⟨_, rfl, OLe.top L _, hl⟩
          | some S1' =>
              rw [hx'] at hn
              obtain ⟨S2', hy', hle⟩ := exitTo_mono hy hn
              refine ⟨⟨some S2', R'.lv⟩, ?_, OLe.of_sle hle, hl⟩
              dsimp only
              rw [hy']; rfl

/-- **Monotone bind**: if the first computation is monotone and the continuation is, so is the bind.
    The generic glue of every case below. -/
theorem bindE_mono {α β : Type} {x x' : Except CErr α} {f f' : α → Except CErr β} {b : β}
    (Ra : α → α → Prop) (Rb : β → β → Prop) (h : bindE x f = .ok b)
    (hx : ∀ a, x = .ok a → ∃ a', x' = .ok a' ∧ Ra a a')
    (hf : ∀ a a' b, Ra a a' → f a = .ok b → ∃ b', f' a' = .ok b' ∧ Rb b b') :
    ∃ b', bindE x' f' = .ok b' ∧ Rb b b' := by
  obtain ⟨a, ha, h⟩ := bindE_ok h
  obtain ⟨a', ha', hr⟩ := hx a ha
  rw [ha']
  exact hf a a' b hr h

/-- `atE` keeps successes, in both directions. -/
theorem atE_ok_iff {α : Type} {k : Nat} {x : Except CErr α} {a : α} : atE k x = .ok a ↔ x = .ok
    a := by
  constructor
  · exact atE_ok
  · intro h; rw [h]; rfl

/-! ### The loop part -/

/-- The leave exit accumulated by the loop check is below its starting accumulator. -/
theorem loopChk_lv_le (L : Layout) (ce : AExpr) (chkB chkP : Nat → SState → Except CErr CRes) :
    ∀ k i S acc RL, loopChk L ce chkB chkP k i S acc = .ok RL → OLe L RL.lv acc := by
  -- Strategy: (1) induction on the remaining iterations, following `loopChk`;
  -- (2) each iteration joins the body's leave exit into the accumulator, which only goes down.
  intro k
  induction k with
  | zero =>
      intro i S acc RL h
      simp only [loopChk] at h
      split at h
      · cases h; exact OLe.refl L _
      · exact absurd (atE_ok h) fail_ne
  | succ k ih =>
      intro i S acc RL h
      simp only [loopChk] at h
      split at h
      · split at h
        · split at h
          · obtain ⟨Rb, _, h⟩ := bindE_ok h
            obtain ⟨acc', hacc, h⟩ := bindE_ok h
            have hs := joinO_le_left hacc
            split at h
            · cases h; exact hs
            · obtain ⟨Rp, _, h⟩ := bindE_ok h
              split at h
              · exact absurd (atE_ok h) fail_ne
              · split at h
                · cases h; exact hs
                · exact (ih _ _ _ _ h).trans hs
          · exact absurd (atE_ok h) fail_ne
        · exact absurd (atE_ok h) fail_ne
      · exact absurd (atE_ok h) fail_ne

/-- **The loop part of the check is monotone**, for body and post checks that are. -/
theorem loopChk_mono (L : Layout) (ce : AExpr) (chkB chkP : Nat → SState → Except CErr CRes)
    (hB : ∀ i T T' R, chkB i T = .ok R → SLe L T T' → ∃ R', chkB i T' = .ok R' ∧ RLe L R R')
    (hP : ∀ i T T' R, chkP i T = .ok R → SLe L T T' → ∃ R', chkP i T' = .ok R' ∧ RLe L R R') :
    ∀ k i S S' acc acc' RL, loopChk L ce chkB chkP k i S acc = .ok RL → SLe L S S' →
      OLe L acc acc' → ∃ RL', loopChk L ce chkB chkP k i S' acc' = .ok RL' ∧ RLe L RL RL' := by
  -- Strategy: (1) induction on the remaining iterations, following `loopChk` on both sides;
  -- (2) the condition's check and static value transfer (`ok_mono`, `stat_mono`);
  -- (3) body and post checks are monotone by hypothesis; accumulators join monotonically;
  -- (4) a path present on the left but absent on the right is below the top.
  intro k
  induction k with
  | zero =>
      intro i S S' acc acc' RL h hS hacc
      simp only [loopChk] at h ⊢
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]
                            exact ⟨AExpr.ok_mono hS ce hc.1, AExpr.stat_mono hS.K ce 0 hc.2⟩)]
        exact ⟨_, rfl, OLe.of_sle hS, hacc⟩
      · exact absurd (atE_ok h) fail_ne
  | succ k ih =>
      intro i S S' acc acc' RL h hS hacc
      simp only [loopChk] at h ⊢
      split at h
      · rename_i hc
        rw [ite_eq_left (AExpr.ok_mono hS ce hc)]
        split at h
        · rename_i v hv
          rw [AExpr.stat_mono hS.K ce v hv]
          dsimp only
          split at h
          · rename_i hv0
            rw [ite_eq_left hv0]
            refine bindE_mono (RLe L) (RLe L) h (fun a ha => ?_) (fun Rb Rb' b hle h => ?_)
            · obtain ⟨R', h1, h2⟩ := hB i S S' a (atE_ok ha) hS
              exact ⟨R', atE_ok_iff.mpr h1, h2⟩
            · refine bindE_mono (OLe L) (RLe L) h (fun a ha => joinO_mono ha hacc hle.2)
                (fun acc1 acc1' b hle1 h => ?_)
              have hlv : OLe L b.lv acc1 := by
                split at h
                · cases h; exact OLe.refl L _
                · obtain ⟨Rp, _, h⟩ := bindE_ok h
                  split at h
                  · exact absurd (atE_ok h) fail_ne
                  · split at h
                    · cases h; exact OLe.refl L _
                    · exact loopChk_lv_le L ce chkB chkP _ _ _ _ _ h
              cases hn' : Rb'.nx with
              | none => exact ⟨_, rfl, OLe.top L _, hlv.trans hle1⟩
              | some Sb' =>
                  have hn := hle.1
                  rw [hn'] at hn
                  split at h
                  · rename_i hnone; rw [hnone] at hn; exact hn.elim
                  rename_i Sb hSb
                  rw [hSb] at hn
                  refine bindE_mono (RLe L) (RLe L) h (fun a ha => ?_) (fun Rp Rp' b hle2 h => ?_)
                  · obtain ⟨R', h1, h2⟩ := hP i Sb Sb' a (atE_ok ha) hn
                    exact ⟨R', atE_ok_iff.mpr h1, h2⟩
                  · split at h
                    · exact absurd (atE_ok h) fail_ne
                    rename_i hplv
                    have hplv' : Rp'.lv = none := by
                      cases hq : Rp.lv with
                      | none => have h2 := hle2.2; rw [hq] at h2; exact OLe.of_none h2
                      | some _ => rw [hq] at hplv; exact absurd rfl hplv
                    rw [hplv']
                    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                    have hlv2 : OLe L b.lv acc1 := by
                      split at h
                      · cases h; exact OLe.refl L _
                      · exact loopChk_lv_le L ce chkB chkP _ _ _ _ _ h
                    cases hp' : Rp'.nx with
                    | none => exact ⟨_, rfl, OLe.top L _, hlv2.trans hle1⟩
                    | some Sp' =>
                        have hp := hle2.1
                        rw [hp'] at hp
                        split at h
                        · rename_i hpn; rw [hpn] at hp; exact hp.elim
                        rename_i Sp hSp
                        rw [hSp] at hp
                        exact ih _ _ _ _ _ _ h hp hle1
          · exact absurd (atE_ok h) fail_ne
        · exact absurd (atE_ok h) fail_ne
      · exact absurd (atE_ok h) fail_ne

/-! ### The statement cases -/

/-- Monotonicity of the check of one statement. -/
def Mono1 (C : Ctx) (x : ACode) : Prop :=
  ∀ fs S S' R, x.check C fs S = .ok R → SLe C.L S S' →
    ∃ R', x.check C fs S' = .ok R' ∧ RLe C.L R R'

/-- Monotonicity of the check of a list (from any index). -/
def MonoL (C : Ctx) (cs : List ACode) : Prop :=
  ∀ fs S S' k R, checkL C fs S k cs = .ok R → SLe C.L S S' →
    ∃ R', checkL C fs S' k cs = .ok R' ∧ RLe C.L R R'

/-- A name that no entry carries is not known. -/
theorem look_none_of_not_mem {K : List (String × U256)} {x : String} (h : x ∉ K.map Prod.fst) :
    look K x = none := by
  cases hl : look K x with
  | none => rfl
  | some v => exact absurd (List.mem_map.mpr ⟨_, look_mem hl, rfl⟩) h

/-- `let x := e`. -/
theorem mono_letE (C : Ctx) (x : String) (e : AExpr) : Mono1 C (.letE x e) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, hS.ns]
                        exact ⟨⟨AExpr.ok_mono hS e hc.1.1, hc.1.2⟩, hc.2⟩)]
    exact ⟨_, rfl, OLe.of_sle ⟨by rw [hS.ns], kset_mono hS.K x (AExpr.stat_mono hS.K e), hS.D,
      FLe.setFlag hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩, trivial⟩
  · split at h <;> (try split at h) <;> exact absurd h fail_ne

/-- `let x`, without a value. -/
theorem mono_let0 (C : Ctx) (x : String) : Mono1 C (.let0 x) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · rename_i hc
    cases h
    rw [ite_eq_left (by rwa [hS.ns])]
    exact ⟨_, rfl, OLe.of_sle ⟨by simp only [SState.letS, hS.ns],
      kset_mono hS.K x (AExpr.stat_mono hS.K (.lit 0)), hS.D,
      FLe.setFlag (e := .lit 0) hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩, trivial⟩
  · exact absurd h fail_ne

/-- `x := e`. -/
theorem mono_assign (C : Ctx) (x : String) (e : AExpr) : Mono1 C (.assign x e) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, hS.ns]
                        exact ⟨⟨AExpr.ok_mono hS e hc.1.1, hc.1.2⟩, hc.2⟩)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, kset_mono hS.K x (AExpr.stat_mono hS.K e), hS.D,
      FLe.setFlag hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩, trivial⟩
  · split at h <;> (try split at h) <;> exact absurd h fail_ne

/-- `pop(e)`: the state is unchanged. -/
theorem mono_pop (C : Ctx) (e : AExpr) : Mono1 C (.pop e) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · rename_i hc
    cases h
    rw [ite_eq_left (AExpr.ok_mono hS e hc)]
    exact ⟨_, rfl, OLe.of_sle hS, trivial⟩
  · exact absurd h fail_ne

/-- `mstore`. -/
theorem mono_store (C : Ctx) (a : AExpr) (r : RegionName) (i : Nat) (e : AExpr) :
    Mono1 C (.store a r i e) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i h1
  split at h
  · exact absurd h fail_ne
  rename_i h2
  split at h
  · rename_i h3
    cases h
    have hae : a.ok C.L S = true ∧ e.ok C.L S = true := by simpa using h1
    rw [ite_eq_right (by simp [AExpr.ok_mono hS a hae.1, AExpr.ok_mono hS e hae.2]),
      ite_eq_right (fits_mono hS.K h2),
      ite_eq_left (AExpr.stat_mono hS.K a _ h3)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _ _, hS.fl⟩, trivial⟩
  · exact absurd h fail_ne

/-- `calldatacopy`. -/
theorem mono_copyCd (C : Ctx) (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr) (w : Nat) :
    Mono1 C (.copyCd dst r i src w) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i h1
  split at h
  · exact absurd h fail_ne
  rename_i h2
  split at h
  · rename_i h3
    cases h
    have hae : dst.ok C.L S = true ∧ src.ok C.L S = true := by simpa using h1
    rw [ite_eq_right (by simp [AExpr.ok_mono hS dst hae.1, AExpr.ok_mono hS src hae.2]),
      ite_eq_right h2,
      ite_eq_left (AExpr.stat_mono hS.K dst _ h3)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _ _, hS.fl⟩, trivial⟩
  · exact absurd h fail_ne

/-- `mcopy`. -/
theorem mono_copyM (C : Ctx) (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr)
    (r' : RegionName) (i' w : Nat) : Mono1 C (.copyM dst r i src r' i' w) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i h1
  split at h
  · exact absurd h fail_ne
  rename_i h2
  split at h
  · exact absurd h fail_ne
  rename_i h3
  split at h
  · rename_i h4
    cases h
    have hae : dst.ok C.L S = true ∧ src.ok C.L S = true := by simpa using h1
    have hall : (List.range w).all (fun k => S.D.has C.L r' (i' + k)) = true := by simpa using h3
    have hall' : (List.range w).all (fun k => S'.D.has C.L r' (i' + k)) = true :=
      List.all_eq_true.mpr fun k hk => hS.D _ _ (List.all_eq_true.mp hall k hk)
    rw [ite_eq_right (by simp [AExpr.ok_mono hS dst hae.1, AExpr.ok_mono hS src hae.2]),
      ite_eq_right h2,
      ite_eq_right (by simp [hall']),
      ite_eq_left ⟨AExpr.stat_mono hS.K dst _ h4.1, AExpr.stat_mono hS.K src _ h4.2⟩]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _ _, hS.fl⟩, trivial⟩
  · exact absurd h fail_ne

/-- `revert(0, 0)`. -/
theorem mono_revert0 (C : Ctx) : Mono1 C .revert0 := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  cases h
  exact ⟨_, rfl, trivial, trivial⟩

/-- `{ b }`. -/
theorem mono_block (C : Ctx) (b : List ACode) (hb : MonoL C b) : Mono1 C (.block b) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  obtain ⟨Rb, hRb, h⟩ := bindE_ok h
  obtain ⟨Rb', hRb', hle⟩ := hb fs S S' 0 Rb hRb hS
  rw [hRb', hS.ns]
  exact exitBlock_mono h hle

/-- `if c { b }`. The one case with an argument: when `c` is unknown from `S` but known from `S'`,
    the result from `S` is a join, which is below the one branch `S'` takes. The body is checked
    from `bodyS` and the skip path continues from `skipS`, both monotone. -/
theorem mono_ifNZ (C : Ctx) (ce : AExpr) (b : List ACode) (hb : MonoL C b) :
    Mono1 C (.ifNZ ce b) := by
  -- Strategy: (1) the condition's check transfers;
  -- (2) a condition known on the left is known with the same value on the right: same branch;
  -- (3) unknown on the left: the left result is a join, below whichever branch the right takes,
  -- or below the right's own join (`joinO_mono`).
  intro fs S S' R h hS
  have hbS := bodyS_mono hS ce
  have hsS := skipS_mono hS ce
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i hc
  have hc' : ce.ok C.L S = true := by simpa using hc
  rw [ite_eq_right (by simp [AExpr.ok_mono hS ce hc'])]
  split at h
  · rename_i v hv
    rw [AExpr.stat_mono hS.K ce v hv]
    dsimp only
    split at h
    · rename_i hv0
      rw [ite_eq_left hv0]
      obtain ⟨Rb, hRb, h⟩ := bindE_ok h
      obtain ⟨Rb', hRb', hle⟩ := hb fs _ _ 0 Rb hRb hbS
      rw [hRb', hS.ns]
      exact exitBlock_mono h hle
    · rename_i hv0
      rw [ite_eq_right hv0]
      cases h
      exact ⟨_, rfl, OLe.of_sle hsS, trivial⟩
  · obtain ⟨Rb, hRb, h⟩ := bindE_ok h
    obtain ⟨Rb2, hRb2, h⟩ := bindE_ok h
    obtain ⟨nx, hnx, h⟩ := bindE_ok h
    cases h
    obtain ⟨Rb', hRb', hle⟩ := hb fs _ _ 0 Rb hRb hbS
    obtain ⟨Rb2', hRb2', hle2⟩ := exitBlock_mono hRb2 hle
    rw [hS.ns]
    cases hv' : ce.stat S'.K with
    | none =>
        obtain ⟨nx', hnx', hle3⟩ := joinO_mono hnx (OLe.of_sle hsS) hle2.1
        refine ⟨⟨nx', Rb2'.lv⟩, ?_, hle3, hle2.2⟩
        simp only [hRb', bindE, hRb2', hnx']
    | some v =>
        dsimp only
        by_cases hv0 : v ≠ 0
        · rw [ite_eq_left hv0, hRb']
          exact ⟨Rb2', hRb2', (joinO_le_right hnx).trans hle2.1, hle2.2⟩
        · rw [ite_eq_right hv0]
          exact ⟨_, rfl, (joinO_le_left hnx).trans (OLe.of_sle hsS), OLe.top _ _⟩

/-- `for { init } c { post } { body }`. -/
theorem mono_forN (C : Ctx) (n : Nat) (init : List ACode) (ce : AExpr) (post body : Nat → List
    ACode)
    (hinit : MonoL C init) (hpost : ∀ i, MonoL C (post i)) (hbody : ∀ i, MonoL C (body i)) :
    Mono1 C (.forN n init ce post body) := by
  -- Strategy: (1) the erasure condition does not depend on the state;
  -- (2) `init` by the list hypothesis; no leave exit on the left gives none on the right;
  -- (3) the loop part by `loopChk_mono` with the body and post blocks; (4) the scope exit.
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i herase
  rw [ite_eq_right herase]
  refine bindE_mono (RLe C.L) (RLe C.L) h (fun a ha => hinit fs S S' 0 a ha hS)
    (fun Ri Ri' b hle h => ?_)
  split at h
  · exact absurd h fail_ne
  rename_i hlv
  have hlv' : Ri'.lv = none := by
    cases hq : Ri.lv with
    | none => have h2 := hle.2; rw [hq] at h2; exact OLe.of_none h2
    | some _ => rw [hq] at hlv; exact absurd rfl hlv
  simp only [hlv', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  split at h
  · rename_i hn
    cases h
    have h1 := hle.1; rw [hn] at h1
    rw [OLe.of_none h1]
    exact ⟨_, rfl, trivial, trivial⟩
  rename_i Si hn
  cases hn' : Ri'.nx with
  | none => exact ⟨_, rfl, OLe.top _ _, OLe.top _ _⟩
  | some Si' =>
      have h1 := hle.1; rw [hn, hn'] at h1
      dsimp only
      rw [hS.ns]
      refine bindE_mono (RLe C.L) (RLe C.L) h (fun a ha => ?_) (fun RL RL' b hle h =>
          exitBlock_mono h hle)
      refine loopChk_mono C.L ce _ _ ?_ ?_ n 0 Si Si' none none a ha h1 trivial
      · intro i T T' R h hT
        obtain ⟨Rb, hRb, h⟩ := bindE_ok h
        obtain ⟨Rb', hRb', hle⟩ := hbody i fs T T' 0 Rb hRb hT
        show ∃ R', bindE (checkL C fs T' 0 (body i)) (exitBlock T'.ns) = _ ∧ _
        rw [hRb', hT.ns]
        exact exitBlock_mono h hle
      · intro i T T' R h hT
        obtain ⟨Rb, hRb, h⟩ := bindE_ok h
        obtain ⟨Rb', hRb', hle⟩ := hpost i fs T T' 0 Rb hRb hT
        show ∃ R', bindE (checkL C fs T' 0 (post i)) (exitBlock T'.ns) = _ ∧ _
        rw [hRb', hT.ns]
        exact exitBlock_mono h hle

/-- **The helper's start state grows with the caller's**: known parameters, slots, flags. Used for
    both kinds of helper call. -/
theorem SLe.fnStart {L : Layout} {S S' : SState} (hS : SLe L S S') {sig : FnSig}
    {args : List AExpr} (hnd : (sig.params ++ sig.rets).Nodup) :
    SLe L (Midfall.Ir.fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean
        (paramFlags S sig.params args))
      (Midfall.Ir.fnStart sig (args.map (AExpr.stat S'.K)) S'.D S'.clean
        (paramFlags S' sig.params args)) := by
  refine ⟨rfl, ?_, hS.D, ?fl⟩
  case fl =>
    rcases hS.fl with hc | ⟨hc, hf⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hc, fun y hy => ?_⟩
      simp only [Midfall.Ir.fnStart, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl (paramFlags_mono hf _ _ y hy)
      · exact Or.inr hy
  refine known_mono _ _ (AExpr.stat_mono hS.K) sig.params args _ _
    (List.nodup_append.mp hnd).1 (fun x hx => look_none_of_not_mem ?_) (KLe.refl _)
  intro hm
  simp only [List.map_map, Function.comp_def, List.map_id'] at hm
  exact (List.nodup_append.mp hnd).2.2 x hx x hm rfl

/-- `[let] rets := f(args)`. -/
theorem mono_call (C : Ctx) (decl : Bool) (rets : List String) (f : String) (args : List AExpr)
    (inst : List ACode) (hinst : MonoL C inst) : Mono1 C (.call decl rets f args inst) := by
  -- Strategy: (1) the argument, arity and erasure conditions transfer (`ok_mono`);
  -- (2) the helper's start state grows with the caller's (`hSf`: known parameters, slots,
  -- flags); (3) the helper body's check by the list hypothesis, then its scope exit and the
  -- join of normal and leave exits; (4) each of the three result shapes is compared field by
  -- field (`known_mono`, `ksetMany_mono`, `FLe.call`).
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i sig hsig
  split at h
  · exact absurd h fail_ne
  rename_i hargs
  have hargs' : args.all (AExpr.ok C.L S) = true := by simpa using hargs
  have hargsS : args.all (AExpr.ok C.L S') = true :=
    List.all_eq_true.mpr fun a ha => AExpr.ok_mono hS a (List.all_eq_true.mp hargs' a ha)
  rw [ite_eq_right (by simp [hargsS])]
  split at h
  · exact absurd h fail_ne
  rename_i har
  rw [ite_eq_right har]
  have har' : args.length = sig.params.length ∧ (sig.params ++ sig.rets).Nodup :=
    (by simpa using har : _ ∧ _).1
  split at h
  · exact absurd h fail_ne
  rename_i herase
  rw [ite_eq_right herase]
  have hSf := hS.fnStart (args := args) har'.2
  simp only [fnStart] at h ⊢ hSf
  refine bindE_mono (RLe C.L) (RLe C.L) h (fun a ha => ?_) (fun Rf Rf' b hle h => ?_)
  · obtain ⟨R', h1, h2⟩ := hinst _ _ _ 0 a (atE_ok ha) hSf
    exact ⟨R', atE_ok_iff.mpr h1, h2⟩
  refine bindE_mono (RLe C.L) (RLe C.L) h (fun a ha => exitBlock_mono ha hle)
    (fun Rf Rf' b hle h => ?_)
  refine bindE_mono (OLe C.L) (RLe C.L) h (fun a ha => joinO_mono ha hle.1 hle.2)
    (fun Sr Sr' b hle h => ?_)
  cases Sr' with
  | none => exact ⟨_, rfl, OLe.top _ _, OLe.top _ _⟩
  | some Sr' =>
      cases Sr with
      | none => exact hle.elim
      | some Sr =>
          have hle : SLe C.L Sr Sr' := hle
          have hrk := ksetMany_mono (look Sr.K) (look Sr'.K) hle.K rets sig.rets S.K S'.K hS.K
          dsimp only at h ⊢
          cases decl with
          | true =>
              simp only [↓reduceIte] at h ⊢
              split at h
              · rename_i hc
                cases h
                rw [ite_eq_left (by rw [hS.ns]; exact hc)]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                refine ⟨_, rfl, OLe.of_sle ⟨by rw [hS.ns], ?_, hle.D,
                  FLe.call inst rets sig.rets hS.fl hle.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩, trivial⟩
                refine known_mono _ _ hle.K rets sig.rets _ _ hc.1.2 (fun x hx => ?_)
                  (hS.K.filter_pred (fun x => decide (x ∉ rets)))
                rw [look_filter_pred (q := fun x => decide (x ∉ rets))]
                simp [hx]
              · exact absurd h fail_ne
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              split at h
              · rename_i hr
                rw [ite_eq_left hr]
                split at h
                · rename_i hsr
                  cases h
                  rw [ite_eq_left hsr]
                  exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hle.D,
                    FLe.call inst [] [] hS.fl hle.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩, trivial⟩
                · exact absurd h fail_ne
              · rename_i hr
                rw [ite_eq_right hr]
                split at h
                · rename_i hc
                  cases h
                  rw [ite_eq_left (by rw [hS.ns]; exact hc)]
                  exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hrk, hle.D,
                    FLe.call inst rets sig.rets hS.fl hle.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩, trivial⟩
                · exact absurd h fail_ne

/-- `leave`. -/
theorem mono_leave (C : Ctx) : Mono1 C .leave := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  cases fs with
  | none => exact absurd h fail_ne
  | some fns =>
      dsimp only at h ⊢
      split at h
      · rename_i hd
        cases h
        rw [ite_eq_left (by rw [hS.ns]; exact hd)]
        exact ⟨_, rfl, trivial, OLe.of_sle ⟨rfl, hS.K.filter_names fns, hS.D,
          FLe.filter _ hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩⟩
      · exact absurd h fail_ne

/-- The address and slot checks of a precompile call are monotone. -/
theorem ioOk_mono {L : Layout} {S S' : SState} (h : SLe L S S') (io : CallIO)
    (hio : ioOk L S io = true) : ioOk L S' io = true := by
  simp only [ioOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hio ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := hio
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨AExpr.ok_mono h _ h1, AExpr.ok_mono h _ h2⟩, AExpr.stat_mono h.K _ _ h3⟩,
    AExpr.stat_mono h.K _ _ h4⟩, h5⟩, h6⟩, fun j hj => h.D _ _ (h7 j hj)⟩,
    fun j hj => h.D _ _ (h8 j hj)⟩, h9⟩, AExpr.ok_mono h _ h10⟩, AExpr.stat_mono h.K _ _ h11⟩

/-- A precompile call that reverts on failure. -/
theorem mono_callRevert (C : Ctx) (s : Nat) (io : CallIO) : Mono1 C (.callRevert s io) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · rename_i hio
    cases h
    rw [ite_eq_left (ioOk_mono hS io hio)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _ _, hS.fl⟩, trivial⟩
  · exact absurd h fail_ne

/-- A precompile call that sets a flag. It needs a clean state, and a state above a clean one is
    clean. -/
theorem mono_callFlag (C : Ctx) (s : Nat) (x : String) (io : CallIO) :
    Mono1 C (.callFlag s x io) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i hc
  have hc' : S.clean = true := by simpa using hc
  rw [ite_eq_right (by simp [hS.fl.clean hc'])]
  split at h
  · exact absurd h fail_ne
  rename_i hx
  rw [ite_eq_right (by rw [hS.ns]; exact hx)]
  split at h
  · rename_i hio
    cases h
    rw [ite_eq_left (ioOk_mono hS io hio)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, kset_mono (o := none) (o' := none) hS.K x (fun _ h => h),
        hS.D.write _ _ _,
      Or.inr ⟨rfl, fun _ h => h⟩⟩, trivial⟩
  · exact absurd h fail_ne

/-- `return(a, 0x20)`. -/
theorem mono_ret (C : Ctx) (a : AExpr) (r : RegionName) (i : Nat) : Mono1 C (.ret a r i) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i hc
  have hc' : S.clean = true := by simpa using hc
  rw [ite_eq_right (by simp [hS.fl.clean hc'])]
  split at h
  · rename_i hok
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨AExpr.ok_mono hS a hok.1.1.1, AExpr.stat_mono hS.K a _ hok.1.1.2⟩, hok.1.2⟩,
        hS.D r i hok.2⟩)]
    exact ⟨_, rfl, trivial, trivial⟩
  · exact absurd h fail_ne

/-- `switch` on a known value: the value stays known, so the same arm is checked, from a larger
    state. -/
theorem mono_switch (C : Ctx) (e : AExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List ACode)
    (harm : ∀ j, MonoL C (arm j)) : Mono1 C (.switch e n key arm) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i h1
  split at h
  · rename_i v hv
    have hok : e.ok C.L S' = true := AExpr.ok_mono hS e (by simpa using h1)
    rw [ite_eq_right (by simp [hok]), AExpr.stat_mono hS.K e v hv]
    obtain ⟨Rb, hRb, h⟩ := bindE_ok h
    obtain ⟨Rb', hRb', hle⟩ := harm _ fs S S' 0 Rb hRb hS
    simp only
    rw [hRb', hS.ns]
    exact exitBlock_mono h hle
  · exact absurd h fail_ne

/-- The key load. -/
theorem mono_codeCopy (C : Ctx) (a dst : AExpr) (w : Nat) : Mono1 C (.codeCopy a dst w) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i ro hro
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [ite_eq_left (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨AExpr.ok_mono hS a hc.1.1.1.1.1.1, AExpr.ok_mono hS dst hc.1.1.1.1.1.2⟩,
        hc.1.1.1.1.2⟩, AExpr.stat_mono hS.K dst _ hc.1.1.1.2⟩, hc.1.1.2⟩, hc.1.2⟩, hc.2⟩)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _ _, hS.fl⟩, trivial⟩
  · exact absurd h fail_ne

/-- The empty list. -/
theorem monoL_nil (C : Ctx) : MonoL C [] := by
  intro fs S S' k R h hS
  simp only [checkL] at h ⊢
  cases h
  exact ⟨_, rfl, OLe.of_sle hS, trivial⟩

/-- A statement followed by a list. -/
theorem monoL_cons (C : Ctx) (x : ACode) (cs : List ACode) (h1 : Mono1 C x) (h2 : MonoL C cs) :
    MonoL C (x :: cs) := by
  -- Strategy: (1) the head by its hypothesis;
  -- (2) a head with no normal exit on the right stops there (below the top);
  -- (3) otherwise the tail by its hypothesis and the leave exits joined monotonically.
  intro fs S S' k R h hS
  simp only [checkL] at h ⊢
  refine bindE_mono (RLe C.L) (RLe C.L) h (fun a ha => ?_) (fun R1 R1' b hle h => ?_)
  · obtain ⟨R', h1', h2'⟩ := h1 fs S S' a (atE_ok ha) hS
    exact ⟨R', atE_ok_iff.mpr h1', h2'⟩
  split at h
  · rename_i hn
    cases h
    have h3 := hle.1; rw [hn] at h3
    rw [OLe.of_none h3]
    exact ⟨_, rfl, trivial, hle.2⟩
  · rename_i S1 hn
    obtain ⟨R2, hR2, h⟩ := bindE_ok h
    obtain ⟨lv, hlv, h⟩ := bindE_ok h
    cases h
    cases hn' : R1'.nx with
    | none => exact ⟨_, rfl, OLe.top _ _, (joinO_le_left hlv).trans hle.2⟩
    | some S1' =>
        have hS1 := hle.1; rw [hn, hn'] at hS1
        obtain ⟨R2', hR2', hle2⟩ := h2 fs S1 S1' (k + 1) R2 hR2 hS1
        obtain ⟨lv', hlv', hle3⟩ := joinO_mono hlv hle.2 hle2.2
        refine ⟨⟨R2'.nx, lv'⟩, ?_, hle2.1, hle3⟩
        simp only [hR2', bindE, hlv']

/-- **`pureOk` is monotone**: a helper body that writes nothing, seen from a state that knows less,
    does so from a state that knows more. -/
theorem pureOk_mono (L : Layout) : ∀ (cs : List ACode) {S S' : SState}, SLe L S S' →
    pureOk L S cs = true → pureOk L S' cs = true
  | [], _, _, _, _ => rfl
  | .letE x e :: cs, S, S', hS, h => by
      simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq, hS.ns] at h ⊢
      exact ⟨⟨⟨AExpr.ok_mono hS e h.1.1.1, h.1.1.2⟩, h.1.2⟩, pureOk_mono L cs
        (S := S.letS x e) (S' := S'.letS x e)
        ⟨by simp only [SState.letS, hS.ns], kset_mono hS.K x (AExpr.stat_mono hS.K e), hS.D,
          FLe.setFlag hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩ h.2⟩
  | .assign x e :: cs, S, S', hS, h => by
      simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq, hS.ns] at h ⊢
      exact ⟨⟨⟨AExpr.ok_mono hS e h.1.1.1, h.1.1.2⟩, h.1.2⟩, pureOk_mono L cs
        (S := S.setS x e) (S' := S'.setS x e)
        ⟨hS.ns, kset_mono hS.K x (AExpr.stat_mono hS.K e), hS.D,
          FLe.setFlag hS.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩ h.2⟩
  | .ifNZ c b :: cs, S, S', hS, h => by
      simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨AExpr.ok_mono hS c h.1.1, AExpr.stat_mono hS.K c 0 h.1.2⟩, pureOk_mono L cs hS h.2⟩
  | .store .. :: _, _, _, _, h | .copyCd .. :: _, _, _, _, h | .copyM .. :: _, _, _, _, h
  | .revert0 :: _, _, _, _, h | .block _ :: _, _, _, _, h | .forN .. :: _, _, _, _, h
  | .call .. :: _, _, _, _, h | .withCall .. :: _, _, _, _, h | .leave :: _, _, _, _, h
  | .callRevert .. :: _, _, _, _, h | .callFlag .. :: _, _, _, _, h | .ret .. :: _, _, _, _, h
  | .switch .. :: _, _, _, _, h | .codeCopy .. :: _, _, _, _, h | .pop _ :: _, _, _, _, h
  | .let0 _ :: _, _, _, _, h => by
      simp [pureOk] at h

/-- `[let] x := e`, with a helper call in `e`. -/
theorem mono_withCall (C : Ctx) (decl : Bool) (x hv : String) (e : AExpr) (f : String)
    (args : List AExpr) (inst : List ACode) : Mono1 C (.withCall decl x hv e f args inst) := by
  -- Strategy: each condition transfers: the arguments and the expression by `ok_mono`, the helper
  -- body by `pureOk_mono`; the others do not depend on the state.
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i sig hsig
  split at h
  · exact absurd h fail_ne
  rename_i hargs
  have hargs' : args.all (AExpr.ok C.L S) = true := by simpa using hargs
  have hargsS : args.all (AExpr.ok C.L S') = true :=
    List.all_eq_true.mpr fun a ha => AExpr.ok_mono hS a (List.all_eq_true.mp hargs' a ha)
  rw [ite_eq_right (by simp [hargsS])]
  split at h
  · exact absurd h fail_ne
  rename_i har
  rw [ite_eq_right har]
  have hnd : (sig.params ++ sig.rets).Nodup := (by simpa using har : (_ ∧ _) ∧ _).1.2
  split at h
  · exact absurd h fail_ne
  rename_i herase
  rw [ite_eq_right herase]
  split at h
  · exact absurd h fail_ne
  rename_i hpure
  have hpure' := pureOk_mono C.L inst (hS.fnStart (args := args) hnd) (by simpa using hpure)
  rw [ite_eq_right (by simp [hpure'])]
  split at h
  · exact absurd h fail_ne
  rename_i hhole
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hhole
  have hek : e.ok C.L { S' with ns := hv :: S'.ns } = true :=
    AExpr.ok_mono (S := { S with ns := hv :: S.ns }) (S' := { S' with ns := hv :: S'.ns })
      ⟨by simp only [hS.ns], hS.K, hS.D, hS.fl⟩ e hhole.2
  rw [ite_eq_right (by rw [hek]; simp [hS.ns, hhole.1.1, hhole.1.2])]
  split at h
  · exact absurd h fail_ne
  rename_i hx
  rw [ite_eq_right hx]
  have hK : KLe (kset S.K x none) (kset S'.K x none) := kset_mono hS.K x fun _ h => h
  have hF : FLe ⟨S.ns, S.K, S.D, S.clean, setFlag S x false⟩
      ⟨S'.ns, S'.K, S'.D, S'.clean, setFlag S' x false⟩ :=
    FLe.filter (fun y => decide (y ≠ x)) hS.fl ⟨rfl, by simp [setFlag]⟩ ⟨rfl, by simp [setFlag]⟩
  rw [hS.ns]
  cases decl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> split at h
  · rename_i hm; cases h; rw [ite_eq_left hm]
    exact ⟨_, rfl, OLe.of_sle ⟨rfl, hK, hS.D, hF.congr rfl rfl rfl rfl⟩, trivial⟩
  · exact absurd h fail_ne
  · rename_i hm; cases h; rw [ite_eq_left hm]
    exact ⟨_, rfl, OLe.of_sle ⟨rfl, hK, hS.D, hF.congr rfl rfl rfl rfl⟩, trivial⟩
  · exact absurd h fail_ne

mutual
/-- **The check is monotone** (one statement).

    In words: if the check accepts `x` from static state `S`, it accepts `x` from every state `S'`
    with the same scope that knows at least the values `S` knows and has at least the meaningful
    slots `S` has; and each exit state of the result from `S'` again knows at least as much as the
    corresponding exit state from `S` (an exit present from `S` may be absent from `S'`: more
    information can show that no run gets there).

    Hypotheses: none beyond the check's acceptance from `S` and `S ≤ S'` (`SLe`).

    What it does not say: that the result from `S'` is the result from `S` (it is larger); anything
    about the meaning (the check's states only describe runs).

    Used by: every coverage proof for a parametric loop (`Midfall.Proofs.Coverage.Triples`). -/
theorem check_mono (C : Ctx) : (x : ACode) → Mono1 C x
  | .letE x e => mono_letE C x e
  | .let0 x => mono_let0 C x
  | .assign x e => mono_assign C x e
  | .store a r i e => mono_store C a r i e
  | .copyCd d r i s w => mono_copyCd C d r i s w
  | .copyM d r i s r' i' w => mono_copyM C d r i s r' i' w
  | .revert0 => mono_revert0 C
  | .block b => mono_block C b (checkL_mono C b)
  | .ifNZ ce b => mono_ifNZ C ce b (checkL_mono C b)
  | .forN n init ce post body =>
      mono_forN C n init ce post body (checkL_mono C init) (fun i => checkL_mono C (post i))
        (fun i => checkL_mono C (body i))
  | .call decl rets f args inst => mono_call C decl rets f args inst (checkL_mono C inst)
  | .withCall decl x h e f args inst => mono_withCall C decl x h e f args inst
  | .leave => mono_leave C
  | .callRevert s io => mono_callRevert C s io
  | .callFlag s x io => mono_callFlag C s x io
  | .ret a r i => mono_ret C a r i
  | .switch e n key arm => mono_switch C e n key arm (fun j => checkL_mono C (arm j))
  | .codeCopy a d w => mono_codeCopy C a d w
  | .pop e => mono_pop C e

/-- **The check is monotone** (a list). -/
theorem checkL_mono (C : Ctx) : (cs : List ACode) → MonoL C cs
  | [] => monoL_nil C
  | x :: cs => monoL_cons C x cs (check_mono C x) (checkL_mono C cs)
end

end Midfall.Proofs.Coverage
