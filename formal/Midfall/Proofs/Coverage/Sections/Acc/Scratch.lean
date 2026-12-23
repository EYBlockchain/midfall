import Midfall.Proofs.Coverage.Sections.Acc.Point

/-!
# Midfall.Proofs.Coverage.Sections.Acc.Scratch: the input of the accumulator's multiplications

## Purpose
The validator writes one pair (a point and a scalar, five words) to a scratch above `data`, and
multiplies it into a point of `data`. This file has the slot bound for that scratch and the
triples of the two steps. Layer: coverage (SPEC §3, §11).

## Main definitions
* `AccAt L P`: **the addresses of the plan `P` are those of words of the layout `L`.**
* `scrD L a w`: the slots of `persD`, and `w` words of `inv` from word `a` on.

## Main statements
* `scrD_next`, `scrD_out`: the scratch grows by a write to it; a write to `data` leaves `persD`.
* `pair_ok`: **the pair is written.** `msm_ok`: **the guarded multiplication.**

## Proof strategy
The scratch starts at the first selector sum or above it. `persD L false` has no selector sum, so
writes to the scratch take no slot of `persD` away (`persD_write`, last case). `scrD` is `invD` of
`Sections/Steps.lean` with a first word that is not 0: the scratch is never below `0x7000`, and
`data` can end below that.

## Assumptions
None (kernel axioms only).

## Not covered
Inputs of more than one pair (an accumulator with scalars for fixed bases).

## References
SPEC §11; `docs/COVERAGE.md` §3; the builder `Midfall/Ir/Blocks/Accumulator.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.AccCheck
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- **The scratch and the two points of the plan `P` are words of the layout `L`.** The planner's
    addresses are numbers, the check's are words of regions; this says that they agree, and that the
    words are inside the regions. -/
structure AccAt (L : Layout) (P : AccPlan) : Prop where
  /-- The scratch starts at word `scratchIx` of `inv`. -/
  sc : P.scratchPtr = L.addr .inv P.scratchIx
  /-- The scratch has room for one pair. -/
  scw : P.scratchIx + 5 ≤ (L.region .inv).words
  /-- The left point is at its word of `data`. -/
  la : P.lhs.addr = L.addr .data P.lhs.ix
  /-- The left point is inside `data`. -/
  lw : P.lhs.ix + 4 ≤ (L.region .data).words
  /-- The right point is at its word of `data`. -/
  ra : P.rhs.addr = L.addr .data P.rhs.ix
  /-- The right point is inside `data`. -/
  rw : P.rhs.ix + 4 ≤ (L.region .data).words

/-- **The slots of `persD`, and `w` words of the scratch from word `a` on.** The slot bound between
    the writes of a pair and the multiplication that reads it. -/
def scrD (L : Layout) (a w : Nat) : DSet := (persD L false).write L .inv a w

section
variable {L : Layout} {m : MainMap}

/-- A written word of the scratch is meaningful in `scrD`. -/
theorem scrD_inv {a w i : Nat} (h1 : a ≤ i) (h2 : i < a + w) :
    (scrD L a w).has L .inv i = true := by
  rw [scrD, DSet.has_write_iff]
  exact Or.inl ⟨rfl, h1, h2⟩

/-- `scrD` has the slots of `persD`: the scratch overwrites none of them. -/
theorem persD_scrD (h : IsMain L m) (hm : m.ok = true) {a w : Nat}
    (hw : a + w ≤ (L.region .inv).words) : DLe L (persD L false) (scrD L a w) := by
  have := invZone h hm
  refine persD_write h hm (DLe.refl _ _) _ _ _ (Or.inr (Or.inr (Or.inr ?_)))
  simp only [Layout.addr, Bool.false_eq_true, ite_false]
  omega

/-- A word of `data` is meaningful in `scrD`. -/
theorem scrD_data (h : IsMain L m) (hm : m.ok = true) {a w i : Nat}
    (hw : a + w ≤ (L.region .inv).words) (hi : i < (L.region .data).words) :
    (scrD L a w).has L .data i = true :=
  persD_scrD h hm hw _ _ (persD_data h hm false hi)

/-- **Writing the `k` words after the first `w`** makes `w + k` words meaningful. -/
theorem scrD_next (h : IsMain L m) (hm : m.ok = true) {a w k : Nat}
    (hw : a + w + k ≤ (L.region .inv).words) :
    DLe L (scrD L a (w + k)) ((scrD L a w).write L .inv (a + w) k) := by
  intro r j hj
  have hz := invZone h hm
  rw [scrD, DSet.has_write_iff] at hj
  rcases hj with ⟨rfl, h1, h2⟩ | ⟨hj, -⟩
  · rw [DSet.has_write_iff]
    by_cases hin : a + w ≤ j
    · exact Or.inl ⟨rfl, hin, by omega⟩
    · exact Or.inr ⟨scrD_inv h1 (by omega), by omega⟩
  · refine persD_write h hm (persD_scrD h hm (by omega)) .inv _ _
      (Or.inr (Or.inr (Or.inr ?_))) _ _ hj
    simp only [Layout.addr, Bool.false_eq_true, ite_false]
    omega

/-- **Writing words of `data`** after the scratch was filled leaves at least `persD`: the bound
    after a multiplication, whose result goes to `data`. -/
theorem scrD_out (h : IsMain L m) (hm : m.ok = true) {a w i k : Nat}
    (hw : a + w ≤ (L.region .inv).words) (hk : i + k ≤ (L.region .data).words) :
    DLe L (persD L false) ((scrD L a w).write L .data i k) :=
  persD_write h hm (persD_scrD h hm hw) .data i k (Or.inl ⟨rfl, hk⟩)

end

section
variable {C : Ctx} {m : MainMap} {fs : Option (List String)} {ns F : List String}
  {K : List (String × U256)} {cl : Bool}

/-- **One pair of a multiplication's input**: `mcopy(x, g, 0x80)` and `mstore(add(x, 0x80), y)`
    write the point in the slot `g` and the scalar `y` to the scratch; the statements `cs` after
    them then start with five meaningful words of it. `hK`: the pointer `x` is known to be the
    address of word `a`. -/
theorem pair_ok (h : IsMain C.L m) (hm : m.ok = true) {x y : String} {g : G1Slot} {a : Nat}
    {cs : List ACode} {T : SState} (hx : x ∈ ns) (hy : y ∈ ns)
    (hK : look K x = some (BitVec.ofNat 256 (C.L.addr .inv a)))
    (hg : g.addr = C.L.addr .data g.ix) (hgw : g.ix + 4 ≤ (C.L.region .data).words)
    (ha : a + 5 ≤ (C.L.region .inv).words)
    (hcs : Acc C fs { ns := ns, K := K, D := scrD C.L a 5, clean := cl, flags := F } cs T) :
    Acc C fs { ns := ns, K := K, D := persD C.L false, clean := cl, flags := F }
      ((g.copyTo (pv x) .inv a).toACode ::
        .store (.op2 .add (.var x) (.lit 0x80)) .inv (a + 4) (.var y) :: cs) T := by
  have hro : C.L.isRom .inv = false := h.isRom (by decide)
  refine Acc.cons (T1 := { ns := ns, K := K, D := scrD C.L a 4, clean := cl, flags := F })
    (Acc1.copyMS (ok_var hx) rfl hK ?_ (by omega)
    hgw hro (fun j hj => persD_data h hm false (by omega)) (DLe.refl _ _))
    (Acc.cons (Acc1.storeS (ok_op2 (ok_var hx) rfl) (ok_var hy) ?_ (by omega) hro
      (scrD_next h hm (w := 4) (k := 1) (by omega))) hcs)
  · show some (BitVec.ofNat 256 g.addr) = _
    rw [hg]
  · simp only [AExpr.stat, hK, Op2.eval, BitVec.ofNat_add_ofNat, Layout.addr, Option.some.injEq]
    exact congrArg (BitVec.ofNat 256) (by omega)

/-- **The guarded multiplication** `if out { out := staticcall(…) }` of the pair in the scratch,
    into the point `g` of `data`.
    * `hF`: no failure is untested, or `out` is a flag. So the call is made only if none has failed.
    * `hil`: the length is a number (`none`), or a variable known to be `0xa0`.
    Afterwards `out` is the only flag, and the scratch is forgotten. -/
theorem msm_ok (h : IsMain C.L m) (hm : m.ok = true) {n : Nat} {g : G1Slot} {a : Nat}
    {il : Option AExpr} (hF : cl = true ∨ "out" ∈ F) (hx : "acc_scratch" ∈ ns) (ho : "out" ∈ ns)
    (hK : look K "acc_scratch" = some (BitVec.ofNat 256 (C.L.addr .inv a)))
    (hKo : look K "out" = none) (hKs : KLe K (scopeK ns K))
    (hg : g.addr = C.L.addr .data g.ix) (hgw : g.ix + 4 ≤ (C.L.region .data).words)
    (ha : a + 5 ≤ (C.L.region .inv).words)
    (hil : il = none ∨ ∃ z, il = some (.var z) ∧ z ∈ ns ∧
      look K z = some (BitVec.ofNat 256 (32 * 5))) :
    Acc1 C fs { ns := ns, K := K, D := scrD C.L a 5, clean := cl, flags := F }
      (.ifNZ (.var "out") [.callFlag n "out"
        ⟨0x0c, .var "acc_scratch", .inv, a, 5, g.e.toAExpr, .data, g.ix, 4, il⟩])
      { ns := ns, K := K, D := persD C.L false, clean := false, flags := ["out"] } := by
  refine Acc1.ifCallFlag hF ho (h.varFree (by decide)) hKo (fun S h1 h2 h3 => ?_)
    (scrD_out h hm ha hgw) (persD_scrD h hm ha) hKs
  refine ioOk_of (ok_var (h1 ▸ hx)) rfl (by rw [h2]; exact hK) ?_ ha hgw (fun j hj => ?_)
    (fun j hj => ?_) (show C.L.isRom .data = false from h.isRom (by decide)) ?_ ?_
  · show some (BitVec.ofNat 256 g.addr) = _
    rw [hg]
  · change j < 5 at hj
    rw [h3]; exact scrD_inv (Nat.le_add_right _ _) (Nat.add_lt_add_left hj a)
  · change j < 4 at hj
    rw [h3]; exact scrD_data h hm ha (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hgw)
  · rcases hil with rfl | ⟨z, rfl, hz, -⟩
    · rfl
    · exact ok_var (h1 ▸ hz)
  · rcases hil with rfl | ⟨z, rfl, -, hz⟩
    · rfl
    · rw [h2]; exact hz

end

end Midfall.Proofs.Coverage.AccCheck
