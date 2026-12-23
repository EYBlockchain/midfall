import Midfall.Proofs.Coverage.Triples
import Midfall.Ir.PCode

/-!
# Midfall.Proofs.Coverage.Seq: sequencing block triples

## Purpose
The pieces a composition of block triples is made of, beyond `Acc.cons` and `Acc.append`
(`Midfall.Proofs.Coverage.Triples`): a stronger pre-state, one-line statements (`let`, `:=`,
`mstore` and `return` at literal addresses) whose posts are functions of the pre-state (PLAN §3,
decision 44), and unrolled blocks of any length. It also fills the state simp set `st_simp`
(`Midfall.Proofs.Coverage.Attr`) with the library lemmas stated in files that cannot see the
attribute. Layer: coverage (SPEC §3, §11).

## Main definitions
* `letLow x e T`: the lower bound after `let x := e` from the bound `T`, without flag
  information.
* `stPost L r i T`: the bound after `mstore` into `r[i]` from the bound `T`.

## Main statements
* `Acc.strengthen`: a stronger pre-state (lists).
* `KLe.kset_fresh`, `kle_scope`: setting a name with no known value only adds knowledge.
* `kle_front`: setting a name to a known value, as a new entry in front.
* `ok_var`, `ok_op2`, `ok_op3`, `ok_load`: the expression check, part by part.
* `Acc1.letE_low`, `Acc1.assign_low`, `Acc1.letE_post`: `let` and `:=` into a lower bound.
* `Acc1.store_lit`, `Acc1.ret_lit`: `mstore` and `return` at a literal address.
* `Acc.rangeMap`, `Acc.rangeFlat`: **the rules for unrolled blocks** (one statement, or a group of
  statements, per index): proved for every length by one induction.

## Proof strategy
Each one-line rule is a corollary of the rule of its form (`Acc1.letE_le`, `Acc1.assign_le`,
`Acc1.store_le` in `Triples`), or one exact evaluation of the check (`Acc1.of_check`); the
unrolled-block rules are inductions on the length with `Acc.append`.

## Assumptions
None.

## References
SPEC §18.7 ("Unrolled blocks cost the same for every size"), §18.8; PLAN §3 decision 44. Proved
in the slice (SPEC §18.8) and moved here.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-! The state simp set: library lemmas and definitions stated in `Ir` (which cannot import the
attribute) and the list lemmas of core. -/
attribute [st_simp] look_kset look_cons List.mem_cons List.mem_append AExpr.ok AExpr.stat slotOk
  Layout.addr PCode.toACode PExpr.toAExpr

/-- **A stronger pre-state** (a list): a triple from `S0` holds from any `S` above `S0`. -/
theorem Acc.strengthen {C : Ctx} {fs : Option (List String)} {S S0 T : SState} {cs : List ACode}
    (h : Acc C fs S0 cs T) (hS : SLe C.L S0 S) : Acc C fs S cs T :=
  fun S' hS' => h S' (hS.trans hS')

/-- Setting a name that has no known value only adds knowledge. Used by `kle_scope`. -/
theorem KLe.kset_fresh {K : List (String × U256)} {x : String} (o : Option U256)
    (h : look K x = none) : KLe K (kset K x o) := by
  intro y v hy
  rw [look_kset]
  by_cases hxy : x = y
  · subst hxy; rw [h] at hy; cases hy
  · rw [ite_eq_right hxy]; exact hy
/-- A name outside the scope has no value in `scopeK`, so setting it only adds knowledge. Used
    for the fresh names of the `x4` block. -/
theorem kle_scope (S : SState) {x : String} (hx : x ∉ S.ns) (o : Option U256) :
    KLe (scopeK S.ns S.K) (kset (scopeK S.ns S.K) x o) :=
  KLe.kset_fresh o (by rw [look_scopeK, ite_eq_right hx])

/-- A name set to a known word: the new entry in front hides an older one. -/
theorem kle_front {K : List (String × U256)} {x : String} {o : Option U256} {v : U256}
    (h : o = some v) : KLe ((x, v) :: K) (kset K x o) := by
  subst h
  intro y w hy
  rw [look_kset]
  rwa [look_cons] at hy

/-! ### Accepted expressions -/

section
variable {L : Layout} {S : SState}

/-- A variable in scope. -/
theorem ok_var {x : String} (h : x ∈ S.ns) : (AExpr.var x).ok L S = true := by
  simp [AExpr.ok, h]

/-- A binary operator. -/
theorem ok_op2 {o : Op2} {a b : AExpr} (h1 : a.ok L S = true) (h2 : b.ok L S = true) :
    (AExpr.op2 o a b).ok L S = true := by simp [AExpr.ok, h1, h2]

/-- A ternary operator. -/
theorem ok_op3 {o : Op3} {a b n : AExpr} (h1 : a.ok L S = true) (h2 : b.ok L S = true)
    (h3 : n.ok L S = true) : (AExpr.op3 o a b n).ok L S = true := by simp [AExpr.ok, h1, h2, h3]

/-- **`mload`**: the address is statically that of a word of the region, and it is meaningful. -/
theorem ok_load {a : AExpr} {r : RegionName} {i : Nat} (h1 : a.ok L S = true)
    (h2 : a.stat S.K = some (BitVec.ofNat 256 (L.addr r i)))
    (h4 : i < (L.region r).words) (h5 : S.D.has L r i = true) :
    (AExpr.load a r i).ok L S = true := by
  simp [AExpr.ok, h1, h2, slotOk, h4, h5]

end

/-- The sum of two literals is known. -/
theorem stat_add (a b : Nat) (K : List (String × U256)) :
    (AExpr.op2 .add (.lit a) (.lit b)).stat K = some (BitVec.ofNat 256 (a + b)) := by
  simp only [AExpr.stat, Op2.eval, BitVec.ofNat_add]

/-! ### One-line statements -/

/-- **`let x := e` into a lower bound without flag information**: from any state that knows at
    least `T`, the check accepts the `let` and knows at least `x :: T.ns`, the values `K'` (any
    part of what it computes) and the slots `T.D`. Hypotheses: `he`, `hx`, the check's three
    conditions (`hf`: `x` is not the key's address variable); `hK`, `K'` below what it computes. -/
theorem Acc1.letE_low {C : Ctx} {fs : Option (List String)} {T : SState}
    {x : String} {e : AExpr} {K' : List (String × U256)} (he : e.ok C.L T = true) (hx : x ∉ T.ns)
    (hf : C.L.varFree x = true) (hK : KLe K' (kset T.K x (e.stat T.K))) :
    Acc1 C fs T (.letE x e) { ns := x :: T.ns, K := K', D := T.D, clean := false, flags := [] } :=
  Acc1.letE_le he hx hf ⟨rfl, hK, DLe.refl _ _, FLe.of_bot rfl rfl⟩

/-- **`x := e` into a lower bound without flag information**, as `Acc1.letE_low`. -/
theorem Acc1.assign_low {C : Ctx} {fs : Option (List String)} {T : SState}
    {x : String} {e : AExpr} {K' : List (String × U256)} (he : e.ok C.L T = true) (hx : x ∈ T.ns)
    (hf : C.L.varFree x = true) (hK : KLe K' (kset T.K x (e.stat T.K))) :
    Acc1 C fs T (.assign x e) { ns := T.ns, K := K', D := T.D, clean := false, flags := [] } :=
  Acc1.assign_le he hx hf ⟨rfl, hK, DLe.refl _ _, FLe.of_bot rfl rfl⟩

/-- The lower bound after `let x := e` from the bound `T`, without flag information: a function
    of `T`. -/
@[st_simp] def letLow (x : String) (e : AExpr) (T : SState) : SState :=
  { ns := x :: T.ns, K := kset T.K x (e.stat T.K), D := T.D, clean := false, flags := [] }

/-- **`let x := e` into `letLow`**. Used for the glue lines of a composition. -/
theorem Acc1.letE_post {C : Ctx} {fs : Option (List String)} {T : SState}
    {x : String} {e : AExpr} (he : e.ok C.L T = true) (hx : x ∉ T.ns)
    (hf : C.L.varFree x = true) :
    Acc1 C fs T (.letE x e) (letLow x e T) :=
  Acc1.letE_low he hx hf (KLe.refl _)

/-- The bound after `mstore` into `r[i]` from the bound `T`: the slot becomes meaningful. -/
@[st_simp] def stPost (L : Layout) (r : RegionName) (i : Nat) (T : SState) : SState :=
  { T with D := T.D.write L r i 1 }

/-- **`mstore` of a literal at a literal address**: the slot becomes meaningful. Hypotheses: `ha`
    the address is the slot's, `hs` the slot is inside its region. Used for the return block. -/
theorem Acc1.store_lit {C : Ctx} {fs : Option (List String)} {T : SState}
    {r : RegionName} {i a c : Nat} (ha : a = C.L.addr r i) (hs : slotOk C.L r i = true)
    (hro : C.L.isRom r = false) :
    Acc1 C fs T (.store (.lit a) r i (.lit c)) (stPost C.L r i T) :=
  Acc1.store_le (by simp [AExpr.ok]) (by simp [AExpr.ok]) hs hro (by simp [AExpr.stat, ha])
    (SLe.refl _ _)

/-- **`return` of a meaningful slot at a literal address, on a clean path**: accepted, and no
    normal exit, so any bound `T'` follows. Hypotheses: `hc` no failure is untested (the check
    accepts `return` only then), `ha`/`hs` the address and the slot, `hD` the slot is
    meaningful. Used for the return block. -/
theorem Acc1.ret_lit {C : Ctx} {fs : Option (List String)} {T T' : SState}
    {r : RegionName} {i a : Nat} (hc : T.clean = true) (ha : a = C.L.addr r i)
    (hs : slotOk C.L r i = true) (hD : T.D.has C.L r i = true) :
    Acc1 C fs T (.ret (.lit a) r i) T' :=
  Acc1.of_check ⟨⟨none, none⟩, by simp [ACode.check, AExpr.ok, AExpr.stat, hs, ha, hc, hD],
    rfl, trivial⟩

/-- **The rule for an unrolled block** (the generator's Rust `for` loops that print one statement
    per index): if statement `k` goes from the bound `T k` to the bound `T (k+1)` for every
    `k < m`, the `m` statements go from `T 0` to `T m`.

    Hypothesis: the step, for a symbolic `k`.

    What it does not say: anything about a statement that leaves (an `Acc` triple has none).

    Used by the `x4` block's triple, for every number of sets. -/
theorem Acc.rangeMap {C : Ctx} {fs : Option (List String)} (g : Nat → ACode) (T : Nat → SState) :
    ∀ m, (∀ k < m, Acc1 C fs (T k) (g k) (T (k + 1))) →
      Acc C fs (T 0) ((List.range m).map g) (T m)
  | 0, _ => Acc.nil (SLe.refl _ _)
  | m + 1, h => by
      rw [List.range_succ, List.map_append]
      exact Acc.append (Acc.rangeMap g T m fun k hk => h k (by omega))
        (Acc.cons (h m (by omega)) (Acc.nil (SLe.refl _ _)))

/-- **The rule for an unrolled block of groups** (`flatMap`, several statements per index): group
    `k` goes from `T k` to `T (k+1)`. As `Acc.rangeMap`; used by the truncated variant of the `x4`
    block. -/
theorem Acc.rangeFlat {C : Ctx} {fs : Option (List String)} (g : Nat → List ACode)
    (T : Nat → SState) : ∀ m, (∀ k < m, Acc C fs (T k) (g k) (T (k + 1))) →
      Acc C fs (T 0) ((List.range m).flatMap g) (T m)
  | 0, _ => Acc.nil (SLe.refl _ _)
  | m + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact Acc.append (Acc.rangeFlat g T m fun k hk => h k (by omega)) (h m (by omega))

end Midfall.Proofs.Coverage
