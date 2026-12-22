import Proto.Code.Sound

/-!
# Proto.Code.Mono: the check is monotone in the static state

## Purpose
The generic tool for coverage proofs "for every parameter": **more information never turns
acceptance into rejection**. If the check accepts a statement from a static state `S`, it accepts
it from every state `S'` that knows at least as much (same names in scope, every value known in
`S` known with the same value in `S'`, every meaningful slot of `S` meaningful in `S'`), and its
result from `S'` again knows at least as much as its result from `S`.

This is what lets a loop's static states be described by *lower bounds* (a family `T j` of simple
states) instead of exactly (the checker's own states carry growing, iteration-dependent lists).

## Main definitions
* `OptLe`, `KLe`, `DLe`, `SLe`, `OLe`, `RLe`: "knows at least as much" on optional values, known
  values, meaningful-slot sets, static states, optional states (where `none`, "no run gets here",
  is the top) and check results.
* `Mono1`, `MonoL`: monotonicity of the check of one statement / of a list.
* `OMono`: the hand-proved blocks' static transfer is monotone (a hypothesis; vacuous for an
  empty table).

## Main statements
* `DSet.has_write`, `DSet.has_join`, `DSet.has_all`: the slot-set operations, read by membership.
  These are the "closed form" of `DSet`: every proof about a `DSet` goes through `has`.
* `AExpr.stat_mono`, `AExpr.ok_mono`: expressions.
* `exitBlock_mono`, `joinO_mono`, `joinO_le_left/right`, `known_mono`, `ksetMany_mono`.
* `loopChk_mono`: the loop part, for any monotone body and post checks.
* `check_mono`, `checkL_mono`: **the check is monotone** (one statement / a list).

## Proof strategy
Structural recursion on `ACode` exactly as for `Proto.Code.Sound.sound`, one lemma per
constructor. Each case inverts the check from `S` (`split at h`, `bindE_ok`), transfers each
condition to `S'` (`ok_mono`, `stat_mono`, `hS.ns`), and compares the results with the order
lemmas. The only case with a real argument is `ifNZ` when the condition becomes known in `S'`:
the result from `S` is a join, which is below either branch.

## Assumptions
`OMono C.L C.OT` (hand-proved blocks). Round 3's definition of the `let … := f(…)` case was
changed (see `Proto.Code.Code`, and the report): it used to keep the old known values of the
declared names, which made the check non-monotone on ill-formed states.

## References
Round 3's `Proto.Code.Code` (the check); SPEC §5.6.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-! ### The orders -/

/-- `o'` knows at least what `o` knows: if `o` is a value, `o'` is the same value. -/
def OptLe (o o' : Option U256) : Prop := ∀ v, o = some v → o' = some v

/-- `K'` knows every value `K` knows (by lookup, so order and duplicates do not matter). -/
def KLe (K K' : List (String × U256)) : Prop := ∀ x v, look K x = some v → look K' x = some v

/-- Every slot meaningful in `D` is meaningful in `D'`. -/
def DLe (L : Layout) (D D' : DSet) : Prop := ∀ r i, D.has L r i = true → D'.has L r i = true

/-- **`S'` knows at least as much as `S`**: same scope, more known values, more meaningful slots. -/
structure SLe (L : Layout) (S S' : SState) : Prop where
  /-- Same names in scope. -/
  ns : S'.ns = S.ns
  /-- More known values. -/
  K  : KLe S.K S'.K
  /-- More meaningful slots. -/
  D  : DLe L S.D S'.D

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
theorem SLe.refl (L : Layout) (S : SState) : SLe L S S := ⟨rfl, KLe.refl _, DLe.refl _ _⟩
/-- Transitivity. -/
theorem SLe.trans {L : Layout} {A B C : SState} (h1 : SLe L A B) (h2 : SLe L B C) : SLe L A C :=
  ⟨h2.ns.trans h1.ns, h1.K.trans h2.K, h1.D.trans h2.D⟩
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
  intro e
  induction e with
  | lit c => intro v hv; exact hv
  | var x => intro v hv; exact h x v hv
  | load => intro v hv; cases hv
  | cd => intro v hv; cases hv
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

/-- **The expression check is monotone.** -/
theorem AExpr.ok_mono {L : Layout} {S S' : SState} (h : SLe L S S') :
    ∀ e : AExpr, e.ok L S = true → e.ok L S' = true := by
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

/-! ### Slot sets, read by membership -/

/-- **Membership after a write**: a new slot, or an old one whose bytes miss the interval. -/
theorem DSet.has_write (L : Layout) (D : DSet) (iv : Nat × Nat) (new : List (RegionName × Nat))
    (r : RegionName) (i : Nat) :
    (D.write L iv new).has L r i =
      (new.contains (r, i) || (ivDisjoint (L.addr r i, 32) iv && D.has L r i)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [DSet.has, DSet.write, Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.mem_append, List.mem_filter, List.all_cons]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h2, Or.inl h1⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inr ⟨h1, h2⟩

/-- **Membership after a join** is membership in both. -/
theorem DSet.has_join (L : Layout) (D1 D2 : DSet) (r : RegionName) (i : Nat) :
    (D1.join L D2).has L r i = (D1.has L r i && D2.has L r i) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [Bool.and_eq_true]
    exact ⟨DSet.has_join_left h, DSet.has_join_right h⟩
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := h1
    have h2' := h2
    simp only [DSet.has, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1 h2
    simp only [DSet.has, DSet.join, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      List.mem_append, List.mem_filter, all_ivUnion, Bool.and_eq_true]
    rcases h1 with h1 | h1
    · exact Or.inl (Or.inl ⟨h1, by
        simp only [DSet.has, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2'
        exact h2'⟩)
    · rcases h2 with h2 | h2
      · by_cases hm : (r, i) ∈ D1.added
        · exact Or.inl (Or.inl ⟨hm, by
            simp only [DSet.has, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h2'
            exact h2'⟩)
        · exact Or.inl (Or.inr ⟨h2, by simp [hm], by
            simp only [DSet.has, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1'
            exact h1'⟩)
      · exact Or.inr ⟨h1, h2⟩

/-- Every slot is in `DSet.all`. -/
theorem DSet.has_all (L : Layout) (r : RegionName) (i : Nat) : DSet.all.has L r i = true := rfl

/-- Writing the same bytes and slots keeps the order. -/
theorem DLe.write {L : Layout} {D D' : DSet} (h : DLe L D D') (iv : Nat × Nat)
    (new : List (RegionName × Nat)) : DLe L (D.write L iv new) (D'.write L iv new) := by
  intro r i hi
  rw [DSet.has_write] at hi ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hi ⊢
  rcases hi with hi | ⟨h1, h2⟩
  · exact Or.inl hi
  · exact Or.inr ⟨h1, h r i h2⟩

/-- Joins are monotone. -/
theorem DLe.join {L : Layout} {A A' B B' : DSet} (ha : DLe L A A') (hb : DLe L B B') :
    DLe L (A.join L B) (A'.join L B') := by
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
        · rw [look_cons, if_neg hy]; exact ih h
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
  · rename_i hxy; rw [if_pos hxy]; exact ho v hy
  · rename_i hxy; rw [if_neg hxy]; exact h y v hy

/-- Restricting known values to a set of names is monotone. -/
theorem KLe.filter_names {K K' : List (String × U256)} (h : KLe K K') (ns : List String) :
    KLe (K.filter fun p => decide (p.1 ∈ ns)) (K'.filter fun p => decide (p.1 ∈ ns)) := by
  intro x v hx
  rw [look_filter_names] at hx ⊢
  split at hx
  · rename_i hm; rw [if_pos hm]; exact h x v hx
  · cases hx

/-- Restricting known values by a predicate on names is monotone. -/
theorem KLe.filter_pred {K K' : List (String × U256)} (h : KLe K K') (q : String → Bool) :
    KLe (K.filter fun p => q p.1) (K'.filter fun p => q p.1) := by
  intro x v hx
  rw [look_filter_pred] at hx ⊢
  split at hx
  · rename_i hm; rw [if_pos hm]; exact h x v hx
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
              rw [look_cons, if_neg (Ne.symm hx.1)]; exact ih os hx.2

/-- **`known` is monotone** in the recorded values, for names without duplicates that the tail
    `T` does not know. The two side conditions are what the check establishes before using
    `known` (`(params ++ rets).Nodup`; the tail is the results' zeros, or the old known values
    with the declared names removed). -/
theorem known_mono {α : Type} (f f' : α → Option U256) (hf : ∀ a v, f a = some v → f' a = some v) :
    ∀ (xs : List String) (ys : List α) (T T' : List (String × U256)), xs.Nodup →
      (∀ x ∈ xs, look T x = none) → KLe T T' →
      KLe (known (xs.zip (ys.map f)) ++ T) (known (xs.zip (ys.map f')) ++ T') := by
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
              · rename_i hxy; rw [if_pos hxy]; exact hy
              · rename_i hxy; rw [if_neg hxy]; exact ih' y v hy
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
                    rw [look_cons, if_neg hxy]; exact h2

/-- `ksetMany` is monotone in the list and in the recorded values. -/
theorem ksetMany_mono {α : Type} (f f' : α → Option U256) (hf : ∀ a v, f a = some v → f' a = some v) :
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

/-! ### Joins, scope exits, binds -/

/-- A join is below its left side. -/
theorem joinS_le_left {L : Layout} {A B J : SState} (h : joinS L A B = .ok J) : SLe L J A := by
  simp only [joinS] at h
  split at h
  · cases h
    exact ⟨rfl, fun x v hx => (look_kjoin hx).1, fun r i hi => DSet.has_join_left hi⟩
  · exact absurd h fail_ne

/-- A join is below its right side. -/
theorem joinS_le_right {L : Layout} {A B J : SState} (h : joinS L A B = .ok J) : SLe L J B := by
  simp only [joinS] at h
  split at h
  · rename_i hns
    cases h
    exact ⟨hns.symm, fun x v hx => (look_kjoin hx).2, fun r i hi => DSet.has_join_right hi⟩
  · exact absurd h fail_ne

/-- Joins are monotone. -/
theorem joinS_mono {L : Layout} {A A' B B' J : SState} (h : joinS L A B = .ok J) (ha : SLe L A A')
    (hb : SLe L B B') : ∃ J', joinS L A' B' = .ok J' ∧ SLe L J J' := by
  simp only [joinS] at h ⊢
  split at h
  · rename_i hns
    cases h
    rw [if_pos (by rw [ha.ns, hb.ns, hns])]
    exact ⟨_, rfl, ha.ns, ha.K.kjoin hb.K, ha.D.join hb.D⟩
  · exact absurd h fail_ne

/-- A join of optional states is below its left side. -/
theorem joinO_le_left {L : Layout} {a b o : Option SState} (h : joinO L a b = .ok o) : OLe L o a := by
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
theorem joinO_le_right {L : Layout} {a b o : Option SState} (h : joinO L a b = .ok o) : OLe L o b := by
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
    (h : exitTo ns S1 = .ok S2) (hS : SLe L S1 S1') : ∃ S2', exitTo ns S1' = .ok S2' ∧ SLe L S2 S2' := by
  simp only [exitTo] at h ⊢
  split at h
  · rename_i hd
    cases h
    rw [if_pos (by rw [hS.ns]; exact hd)]
    exact ⟨_, rfl, rfl, hS.K.filter_names ns, hS.D⟩
  · exact absurd h fail_ne

/-- Leaving a block is monotone. -/
theorem exitBlock_mono {L : Layout} {ns : List String} {R R' Q : CRes}
    (h : exitBlock ns R = .ok Q) (hR : RLe L R R') : ∃ Q', exitBlock ns R' = .ok Q' ∧ RLe L Q Q' := by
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

/-- **Monotone bind**: if the first computation is monotone and the continuation is, so is the
    bind. The generic glue of every case below. -/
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
theorem atE_ok_iff {α : Type} {k : Nat} {x : Except CErr α} {a : α} : atE k x = .ok a ↔ x = .ok a := by
  constructor
  · exact atE_ok
  · intro h; rw [h]; rfl

/-! ### The loop part -/

/-- The leave exit accumulated by the loop check is below its starting accumulator. -/
theorem loopChk_lv_le (L : Layout) (ce : AExpr) (chkB chkP : Nat → SState → Except CErr CRes) :
    ∀ k i S acc RL, loopChk L ce chkB chkP k i S acc = .ok RL → OLe L RL.lv acc := by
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
  intro k
  induction k with
  | zero =>
      intro i S S' acc acc' RL h hS hacc
      simp only [loopChk] at h ⊢
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]
                       exact ⟨AExpr.ok_mono hS ce hc.1, AExpr.stat_mono hS.K ce 0 hc.2⟩)]
        exact ⟨_, rfl, OLe.of_sle hS, hacc⟩
      · exact absurd (atE_ok h) fail_ne
  | succ k ih =>
      intro i S S' acc acc' RL h hS hacc
      simp only [loopChk] at h ⊢
      split at h
      · rename_i hc
        rw [if_pos (AExpr.ok_mono hS ce hc)]
        split at h
        · rename_i v hv
          rw [AExpr.stat_mono hS.K ce v hv]
          dsimp only
          split at h
          · rename_i hv0
            rw [if_pos hv0]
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

/-- **The hand-proved blocks' static transfer is monotone**: their precondition survives more
    information and their post state grows with the state before. -/
def OMono (L : Layout) (OT : OTable) : Prop :=
  ∀ id e, OT id = some e → ∀ S S', SLe L S S' → e.pre S = true →
    e.pre S' = true ∧ SLe L (e.post S) (e.post S')

/-- An empty table of hand-proved blocks is monotone. -/
theorem OMono.empty (L : Layout) : OMono L (fun _ => none) := fun _ _ h => by cases h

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
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, hS.ns]
                   exact ⟨AExpr.ok_mono hS e hc.1, hc.2⟩)]
    exact ⟨_, rfl, OLe.of_sle ⟨by rw [hS.ns], kset_mono hS.K x (AExpr.stat_mono hS.K e), hS.D⟩,
      trivial⟩
  · split at h <;> exact absurd h fail_ne

/-- `x := e`. -/
theorem mono_assign (C : Ctx) (x : String) (e : AExpr) : Mono1 C (.assign x e) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, hS.ns]
                   exact ⟨AExpr.ok_mono hS e hc.1, hc.2⟩)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, kset_mono hS.K x (AExpr.stat_mono hS.K e), hS.D⟩, trivial⟩
  · split at h <;> exact absurd h fail_ne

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
    rw [if_neg (by simp [AExpr.ok_mono hS a hae.1, AExpr.ok_mono hS e hae.2]), if_neg h2,
      if_pos (AExpr.stat_mono hS.K a _ h3)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _⟩, trivial⟩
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
    rw [if_neg (by simp [AExpr.ok_mono hS dst hae.1, AExpr.ok_mono hS src hae.2]), if_neg h2,
      if_pos (AExpr.stat_mono hS.K dst _ h3)]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _⟩, trivial⟩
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
    rw [if_neg (by simp [AExpr.ok_mono hS dst hae.1, AExpr.ok_mono hS src hae.2]), if_neg h2,
      if_neg (by simp [hall']),
      if_pos ⟨AExpr.stat_mono hS.K dst _ h4.1, AExpr.stat_mono hS.K src _ h4.2⟩]
    exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hS.D.write _ _⟩, trivial⟩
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

/-- `if c { b }`. The one case with an argument: when `c` is unknown from `S` but known from
    `S'`, the result from `S` is a join, which is below the one branch `S'` takes. -/
theorem mono_ifNZ (C : Ctx) (ce : AExpr) (b : List ACode) (hb : MonoL C b) :
    Mono1 C (.ifNZ ce b) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i hc
  have hc' : ce.ok C.L S = true := by simpa using hc
  rw [if_neg (by simp [AExpr.ok_mono hS ce hc'])]
  split at h
  · rename_i v hv
    rw [AExpr.stat_mono hS.K ce v hv]
    dsimp only
    split at h
    · rename_i hv0
      rw [if_pos hv0]
      obtain ⟨Rb, hRb, h⟩ := bindE_ok h
      obtain ⟨Rb', hRb', hle⟩ := hb fs S S' 0 Rb hRb hS
      rw [hRb', hS.ns]
      exact exitBlock_mono h hle
    · rename_i hv0
      rw [if_neg hv0]
      cases h
      exact ⟨_, rfl, OLe.of_sle hS, trivial⟩
  · obtain ⟨Rb, hRb, h⟩ := bindE_ok h
    obtain ⟨Rb2, hRb2, h⟩ := bindE_ok h
    obtain ⟨nx, hnx, h⟩ := bindE_ok h
    cases h
    obtain ⟨Rb', hRb', hle⟩ := hb fs S S' 0 Rb hRb hS
    obtain ⟨Rb2', hRb2', hle2⟩ := exitBlock_mono hRb2 hle
    rw [hS.ns]
    cases hv' : ce.stat S'.K with
    | none =>
        obtain ⟨nx', hnx', hle3⟩ := joinO_mono hnx (OLe.of_sle hS) hle2.1
        refine ⟨⟨nx', Rb2'.lv⟩, ?_, hle3, hle2.2⟩
        simp only [hRb', bindE, hRb2', hnx']
    | some v =>
        dsimp only
        by_cases hv0 : v ≠ 0
        · rw [if_pos hv0, hRb']
          exact ⟨Rb2', hRb2', (joinO_le_right hnx).trans hle2.1, hle2.2⟩
        · rw [if_neg hv0]
          exact ⟨_, rfl, (joinO_le_left hnx).trans (OLe.of_sle hS), OLe.top _ _⟩

/-- `for { init } c { post } { body }`. -/
theorem mono_forN (C : Ctx) (n : Nat) (init : List ACode) (ce : AExpr) (post body : Nat → List ACode)
    (hinit : MonoL C init) (hpost : ∀ i, MonoL C (post i)) (hbody : ∀ i, MonoL C (body i)) :
    Mono1 C (.forN n init ce post body) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i herase
  rw [if_neg herase]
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
      refine bindE_mono (RLe C.L) (RLe C.L) h (fun a ha => ?_) (fun RL RL' b hle h => exitBlock_mono h hle)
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

/-- `[let] rets := f(args)`. -/
theorem mono_call (C : Ctx) (decl : Bool) (rets : List String) (f : String) (args : List AExpr)
    (inst : List ACode) (hinst : MonoL C inst) : Mono1 C (.call decl rets f args inst) := by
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
  rw [if_neg (by simp [hargsS])]
  split at h
  · exact absurd h fail_ne
  rename_i har
  rw [if_neg har]
  have har' : args.length = sig.params.length ∧ (sig.params ++ sig.rets).Nodup := by simpa using har
  split at h
  · exact absurd h fail_ne
  rename_i herase
  rw [if_neg herase]
  simp only [fnStart] at h ⊢
  -- The helper's start state grows with the caller's.
  have hSf : SLe C.L ⟨sig.params ++ sig.rets, known (sig.params.zip (args.map (AExpr.stat S.K))) ++
      sig.rets.map (·, 0), S.D⟩ ⟨sig.params ++ sig.rets, known (sig.params.zip
      (args.map (AExpr.stat S'.K))) ++ sig.rets.map (·, 0), S'.D⟩ := by
    refine ⟨rfl, ?_, hS.D⟩
    refine known_mono _ _ (AExpr.stat_mono hS.K) sig.params args _ _
      (List.nodup_append.mp har'.2).1 (fun x hx => look_none_of_not_mem ?_) (KLe.refl _)
    intro hm
    simp only [List.map_map, Function.comp_def, List.map_id'] at hm
    exact (List.nodup_append.mp har'.2).2.2 x hx x hm rfl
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
                rw [if_pos (by rw [hS.ns]; exact hc)]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                refine ⟨_, rfl, OLe.of_sle ⟨by rw [hS.ns], ?_, hle.D⟩, trivial⟩
                refine known_mono _ _ hle.K rets sig.rets _ _ hc.1.2 (fun x hx => ?_)
                  (hS.K.filter_pred (fun x => decide (x ∉ rets)))
                rw [look_filter_pred (q := fun x => decide (x ∉ rets))]
                simp [hx]
              · exact absurd h fail_ne
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              split at h
              · rename_i hr
                rw [if_pos hr]
                split at h
                · rename_i hsr
                  cases h
                  rw [if_pos hsr]
                  exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hS.K, hle.D⟩, trivial⟩
                · exact absurd h fail_ne
              · rename_i hr
                rw [if_neg hr]
                split at h
                · rename_i hc
                  cases h
                  rw [if_pos (by rw [hS.ns]; exact hc)]
                  exact ⟨_, rfl, OLe.of_sle ⟨hS.ns, hrk, hle.D⟩, trivial⟩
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
        rw [if_pos (by rw [hS.ns]; exact hd)]
        exact ⟨_, rfl, trivial, OLe.of_sle ⟨rfl, hS.K.filter_names fns, hS.D⟩⟩
      · exact absurd h fail_ne

/-- A hand-proved block. -/
theorem mono_opaque (C : Ctx) (hO : OMono C.L C.OT) (id : Nat) : Mono1 C (.opaque id) := by
  intro fs S S' R h hS
  simp only [ACode.check] at h ⊢
  split at h
  · exact absurd h fail_ne
  rename_i e he
  split at h
  · rename_i hp
    cases h
    obtain ⟨hp', hle⟩ := hO id e he S S' hS hp
    rw [if_pos hp']
    exact ⟨_, rfl, OLe.of_sle hle, trivial⟩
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

mutual
/-- **The check is monotone** (one statement).

    In words: if the check accepts `x` from static state `S`, it accepts `x` from every state
    `S'` with the same scope that knows at least the values `S` knows and has at least the
    meaningful slots `S` has; and each exit state of the result from `S'` again knows at least as
    much as the corresponding exit state from `S` (an exit present from `S` may be absent from
    `S'`: more information can show that no run gets there).

    Hypotheses: `hO`, the hand-proved blocks' static transfer is monotone (vacuous for an empty
    table, `OMono.empty`).

    What it does not say: that the result from `S'` is the result from `S` (it is larger); anything
    about the meaning (the check's states only describe runs).

    Used by: every coverage proof for a parametric loop (`Proto.Code.LoopGen`). -/
theorem check_mono (C : Ctx) (hO : OMono C.L C.OT) : (x : ACode) → Mono1 C x
  | .letE x e => mono_letE C x e
  | .assign x e => mono_assign C x e
  | .store a r i e => mono_store C a r i e
  | .copyCd d r i s w => mono_copyCd C d r i s w
  | .copyM d r i s r' i' w => mono_copyM C d r i s r' i' w
  | .revert0 => mono_revert0 C
  | .block b => mono_block C b (checkL_mono C hO b)
  | .ifNZ ce b => mono_ifNZ C ce b (checkL_mono C hO b)
  | .forN n init ce post body =>
      mono_forN C n init ce post body (checkL_mono C hO init) (fun i => checkL_mono C hO (post i))
        (fun i => checkL_mono C hO (body i))
  | .call decl rets f args inst => mono_call C decl rets f args inst (checkL_mono C hO inst)
  | .leave => mono_leave C
  | .opaque id => mono_opaque C hO id

/-- **The check is monotone** (a list). -/
theorem checkL_mono (C : Ctx) (hO : OMono C.L C.OT) : (cs : List ACode) → MonoL C cs
  | [] => monoL_nil C
  | x :: cs => monoL_cons C x cs (check_mono C hO x) (checkL_mono C hO cs)
end

end Proto.AC
