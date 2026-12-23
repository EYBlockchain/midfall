import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Coverage.Sections.Leave
import Midfall.Proofs.Coverage.Sections.Common

/-!
# Midfall.Proofs.Coverage.Sections.Rules: one rule per statement, for bounds with a flag side

## Purpose
The rules of `Seq` (`Acc1.letE_low`, …) end in a bound without flag information. A block that makes
a precompile call and tests its result later needs the flag side at every step: clean before the
call, the flag after it. This file has one rule per statement that keeps the flag side of the bound.
`Midfall.Proofs.Coverage.Sections.Steps` has the tactics that apply them. Used by the Lagrange
section, the final pairing and the accumulator's check. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `Acc1.letV`, `Acc1.letU`, `Acc1.setV`, `Acc1.setU`: `let` and `:=` of a known word and of an
  unknown one.
* `Acc1.storeS`, `Acc1.copyMS`, `Acc1.callFlagS`: `mstore`, `mcopy`, a flag call.
* `Acc1.blockS`, `Acc1.guardS`, `Acc1.skip`, `Acc1V.ifLeave`: a block; the test of a flag; an `if`
  that is never taken; an `if` whose body leaves.
* `Acc1.loopS`: a counted loop whose head bounds have one scope and one flag side.
* `ok_…`, `ioOk_of`, `stat_…`: the expression check (more of it in `Seq`), the memory conditions of
  a call, and the value of a condition on known numbers.
* `KLe.of_forall`: reading lists of known values.

## Proof strategy
The rules of `let`, `:=`, `mstore` and the flag call are corollaries of the rule of their form
(`Acc1.letE_le`, `Acc1.assign_le`, `Acc1.store_le`, `Acc1.callFlag_le` in `Triples`): each proves
the one comparison with the state that the check computes. The others are one exact evaluation of
the check at the bound (`Acc1.of_check`), or the block, `if` and loop rules.

## Assumptions
None.

## References
`Midfall/Proofs/Coverage/Seq.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-! ### Known values -/

/-- **A list of known values is below another** if each of its entries is known there. -/
theorem KLe.of_forall {K' K : List (String × U256)}
    (h : ∀ p ∈ K', look K p.1 = some p.2) : KLe K' K :=
  fun _ _ hy => h _ (look_mem hy)

/-! ### The expression check, rule by rule -/

section
variable {L : Layout} {S : SState}

/-- A unary operator. -/
theorem ok_op1 {o : Op1} {a : AExpr} (h : a.ok L S = true) : (AExpr.op1 o a).ok L S = true := h

/-- `calldataload`. -/
theorem ok_cd {a : AExpr} (h : a.ok L S = true) : (AExpr.cd a).ok L S = true := h

/-- **The checks of a precompile call**, one by one. -/
theorem ioOk_of {io : CallIO} (h1 : io.inE.ok L S = true) (h2 : io.outE.ok L S = true)
    (h3 : io.inE.stat S.K = some (BitVec.ofNat 256 (L.addr io.inR io.inI)))
    (h4 : io.outE.stat S.K = some (BitVec.ofNat 256 (L.addr io.outR io.outI)))
    (h5 : io.inI + io.inW ≤ (L.region io.inR).words)
    (h6 : io.outI + io.outW ≤ (L.region io.outR).words)
    (h7 : ∀ j < io.inW, S.D.has L io.inR (io.inI + j) = true)
    (h8 : ∀ j < io.outW, S.D.has L io.outR (io.outI + j) = true) (h9 : L.isRom io.outR = false)
    (h10 : io.lenE.ok L S = true) (h11 : io.lenE.stat S.K = some (BitVec.ofNat 256 (32 * io.inW))) :
    ioOk L S io = true := by
  simp only [ioOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true']
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩

end

/-! ### The value of a condition on known numbers -/

section
variable {K : List (String × U256)} {a b : AExpr} {x y : Nat}

/-- A loop's condition: `lt` of two known numbers whose order is that of `j` and `n`. -/
theorem stat_lt_iff {j n : Nat} (ha : a.stat K = some (BitVec.ofNat 256 x))
    (hb : b.stat K = some (BitVec.ofNat 256 y)) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (h : x < y ↔ j < n) : (AExpr.op2 .lt a b).stat K = some (b2w (decide (j < n))) := by
  rw [stat_lt ha hb hx hy, decide_eq_decide.mpr h]

/-- `lt` of a number and one that is not above it is 0. -/
theorem stat_lt_zero (ha : a.stat K = some (BitVec.ofNat 256 x))
    (hb : b.stat K = some (BitVec.ofNat 256 y)) (h : y ≤ x) (hx : x < 2 ^ 256) :
    (AExpr.op2 .lt a b).stat K = some 0 := by
  rw [stat_lt ha hb hx (by omega), decide_eq_false (by omega)]; rfl

/-- `eq` of two different numbers is 0. -/
theorem stat_eq_zero (ha : a.stat K = some (BitVec.ofNat 256 x))
    (hb : b.stat K = some (BitVec.ofNat 256 y)) (h : x ≠ y) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (AExpr.op2 .eq a b).stat K = some 0 := by
  have hne : BitVec.ofNat 256 x ≠ BitVec.ofNat 256 y := fun e => h (by
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
  simp [AExpr.stat, ha, hb, Op2.eval, b2w, hne]

/-- `iszero` of a positive number is 0. -/
theorem stat_iszero_zero (ha : a.stat K = some (BitVec.ofNat 256 x)) (h : 0 < x)
    (hx : x < 2 ^ 256) : (AExpr.op1 .iszero a).stat K = some 0 := by
  have hne : BitVec.ofNat 256 x ≠ 0#256 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    simp at this; omega
  simp [AExpr.stat, ha, Op1.eval, b2w, hne]

end

/-! ### One rule per statement

The bounds are written field by field, so that a goal's bound stays a plain list of names, values,
slots and flags along a chain of steps. -/

variable {C : Ctx} {fs : Option (List String)} {ns : List String} {K : List (String × U256)}
  {D : DSet} {cl : Bool} {F : List String}

/-- Setting a variable keeps the flag side of a bound, if the variable is no flag or gets a flag. -/
theorem fle_setFlag {x : String} {b : Bool} {ns' : List String} {K' : List (String × U256)}
    {D' : DSet} (h : x ∈ F → b = true) :
    FLe { ns := ns, K := K, D := D, clean := cl, flags := F }
      { ns := ns', K := K', D := D', clean := cl,
        flags := setFlag { ns := ns, K := K, D := D, clean := cl, flags := F } x b } := by
  cases cl
  · refine Or.inr ⟨rfl, fun y hy => ?_⟩
    simp only [setFlag] at *
    by_cases e : y = x
    · subst e; simp [h hy]
    · split <;> simp [hy, e]
  · exact Or.inl rfl

/-- **`let x := e` of a known word.** -/
theorem Acc1.letV {x : String} {e : AExpr} (v : Nat)
    (he : e.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (hv : e.stat K = some (BitVec.ofNat 256 v)) (hx : x ∉ ns) (hf : C.L.varFree x = true)
    (hF : x ∉ F) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.letE x e)
      { ns := x :: ns, K := (x, BitVec.ofNat 256 v) :: K, D := D, clean := cl, flags := F } :=
  Acc1.letE_le he hx hf ⟨rfl, kle_front hv, DLe.refl _ _, fle_setFlag fun h => absurd h hF⟩

/-- **`let x := e` of a word that is not known.** -/
theorem Acc1.letU {x : String} {e : AExpr}
    (he : e.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true) (hx : x ∉ ns)
    (hf : C.L.varFree x = true) (hF : x ∉ F) (hK : look K x = none) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.letE x e)
      { ns := x :: ns, K := K, D := D, clean := cl, flags := F } :=
  Acc1.letE_le he hx hf ⟨rfl, KLe.kset_fresh _ hK, DLe.refl _ _, fle_setFlag fun h => absurd h hF⟩

/-- **`x := e` of a known word.** -/
theorem Acc1.setV {x : String} {e : AExpr} (v : Nat)
    (he : e.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (hv : e.stat K = some (BitVec.ofNat 256 v)) (hx : x ∈ ns) (hf : C.L.varFree x = true)
    (hF : x ∉ F) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.assign x e)
      { ns := ns, K := (x, BitVec.ofNat 256 v) :: K, D := D, clean := cl, flags := F } :=
  Acc1.assign_le he hx hf ⟨rfl, kle_front hv, DLe.refl _ _, fle_setFlag fun h => absurd h hF⟩

/-- **`x := e` of a word that is not known.** If `x` is a flag, `e` must be a flag expression. -/
theorem Acc1.setU {x : String} {e : AExpr}
    (he : e.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true) (hx : x ∈ ns)
    (hf : C.L.varFree x = true)
    (hF : x ∈ F → isFlagE { ns := ns, K := K, D := D, clean := cl, flags := F } e = true)
    (hK : look K x = none) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.assign x e)
      { ns := ns, K := K, D := D, clean := cl, flags := F } :=
  Acc1.assign_le he hx hf ⟨rfl, KLe.kset_fresh _ hK, DLe.refl _ _, fle_setFlag hF⟩

/-- **`mstore`** into `r[i]`, into any slots `D'` below the slots after it. -/
theorem Acc1.storeS {a e : AExpr} {r : RegionName} {i : Nat} {D' : DSet}
    (ha : a.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (he : e.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (hv : a.stat K = some (BitVec.ofNat 256 (C.L.addr r i)))
    (hi : i < (C.L.region r).words) (hro : C.L.isRom r = false)
    (hD : DLe C.L D' (D.write C.L r i 1)) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.store a r i e)
      { ns := ns, K := K, D := D', clean := cl, flags := F } :=
  Acc1.store_le ha he (by simp [slotOk, hi]) hro hv ⟨rfl, KLe.refl _, hD, FLe.refl _⟩

/-- **`mcopy`** of `w` words from `r'[i' …]` to `r[i …]`. -/
theorem Acc1.copyMS {d s : AExpr} {r r' : RegionName} {i i' w : Nat} {D' : DSet}
    (hd : d.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (hs : s.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (hv : d.stat K = some (BitVec.ofNat 256 (C.L.addr r i)))
    (hv' : s.stat K = some (BitVec.ofNat 256 (C.L.addr r' i')))
    (hi : i + w ≤ (C.L.region r).words) (hi' : i' + w ≤ (C.L.region r').words)
    (hro : C.L.isRom r = false) (hm : ∀ j < w, D.has C.L r' (i' + j) = true)
    (hD : DLe C.L D' (D.write C.L r i w)) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.copyM d r i s r' i' w)
      { ns := ns, K := K, D := D', clean := cl, flags := F } :=
  Acc1.of_check
    ⟨⟨some { ns := ns, K := K, D := D.write C.L r i w, clean := cl, flags := F }, none⟩, by
    have hm' : ((List.range w).all fun k => D.has C.L r' (i' + k)) = true := by
      simpa [List.all_eq_true] using hm
    simp only [ACode.check, hd, hs, hro, hm', hv, hv', hi, hi']
    simp, rfl, rfl, KLe.refl _, hD, FLe.refl _⟩

/-- **A flag call** from a clean bound, `x := staticcall(…, inE, len, outE, …)` with the input
    `ri[ii … ii+wi]` and the output `ro[io … io+wo]`: the flag `x` is the only one after it, and its
    value is not known. Hypotheses: the two pointers are accepted and evaluate to the addresses of
    their slots; the slots lie in their regions and are meaningful. -/
theorem Acc1.callFlagS {n a : Nat} {x : String} {ei eo : AExpr} {ri ro : RegionName}
    {ii wi io wo : Nat} {D' : DSet} (hx : x ∈ ns) (hf : C.L.varFree x = true) (hK : look K x = none)
    (h1 : ei.ok C.L { ns := ns, K := K, D := D, clean := true, flags := F } = true)
    (h2 : eo.ok C.L { ns := ns, K := K, D := D, clean := true, flags := F } = true)
    (h3 : ei.stat K = some (BitVec.ofNat 256 (C.L.addr ri ii)))
    (h4 : eo.stat K = some (BitVec.ofNat 256 (C.L.addr ro io)))
    (h5 : ii + wi ≤ (C.L.region ri).words) (h6 : io + wo ≤ (C.L.region ro).words)
    (h7 : ∀ j < wi, D.has C.L ri (ii + j) = true) (h8 : ∀ j < wo, D.has C.L ro (io + j) = true)
    (h9 : C.L.isRom ro = false) (hD : DLe C.L D' (D.write C.L ro io wo)) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := true, flags := F }
      (.callFlag n x ⟨a, ei, ri, ii, wi, eo, ro, io, wo, none⟩)
      { ns := ns, K := K, D := D', clean := false, flags := [x] } :=
  have hio : ioOk C.L { ns := ns, K := K, D := D, clean := true, flags := F }
    ⟨a, ei, ri, ii, wi, eo, ro, io, wo, none⟩ = true :=
    ioOk_of h1 h2 h3 h4 h5 h6 h7 h8 h9 rfl rfl
  Acc1.callFlag_le rfl hx hf hio ⟨rfl, KLe.kset_fresh none hK, hD, Or.inr ⟨rfl, fun _ h => h⟩⟩

/-- What a scope exit leaves of a bound: the names `ns`, the values `K'` and the flags `F'` of
    names in `ns`. -/
theorem sle_exit {L : Layout} {xs : List String} {K' : List (String × U256)} {F' : List String}
    (hK : KLe K' (scopeK ns K)) (hF : ∀ y ∈ F', y ∈ F ∧ y ∈ ns) :
    ∃ T', exitTo ns { ns := xs ++ ns, K := K, D := D, clean := cl, flags := F } = .ok T' ∧ SLe L
      { ns := ns, K := K', D := D, clean := cl, flags := F' } T' := by
  refine ⟨_, exitTo_cons rfl, rfl, hK, DLe.refl _ _, ?_⟩
  cases cl
  · exact Or.inr ⟨rfl, fun y hy => List.mem_filter.mpr ⟨(hF y hy).1, by simp [(hF y hy).2]⟩⟩
  · exact Or.inl rfl

/-- **A block**: its names `xs` are dropped, the values `K'` and the flags `F'` are of names that
    stay. -/
theorem Acc1.blockS (xs : List String) {b : List ACode} {K1 K' : List (String × U256)} {D1 : DSet}
    {cl1 : Bool} {F1 F' : List String}
    (h : Acc C fs { ns := ns, K := K, D := D, clean := cl, flags := F } b
        { ns := xs ++ ns, K := K1, D := D1, clean := cl1, flags := F1 })
    (hK : KLe K' (scopeK ns K1)) (hF : ∀ y ∈ F', y ∈ F1 ∧ y ∈ ns) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F } (.block b)
      { ns := ns, K := K', D := D1, clean := cl1, flags := F' } := by
  obtain ⟨T', he, hle⟩ := sle_exit (L := C.L) (xs := xs) (D := D1) (cl := cl1) hK hF
  exact (Acc1.block h he).weaken hle

/-- **The test of a flag**, `if iszero(x) { revert(0, 0) }`: afterwards the state is clean. -/
theorem Acc1.guardS {x : String} (hx : x ∈ ns) (hF : cl = true ∨ x ∈ F) (hK : look K x = none) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F }
      (.ifNZ (.op1 .iszero (.var x)) [.revert0])
      { ns := ns, K := K, D := D, clean := true, flags := [] } := by
  refine Acc1.of_check ⟨_, check_guard_unknown (c := .op1 .iszero (.var x)) (ok_op1 (ok_var hx))
    (by simp [AExpr.stat, hK]), rfl, ?_⟩
  unfold skipS
  rcases hF with rfl | h
  · split <;> exact ⟨rfl, KLe.refl _, DLe.refl _ _, Or.inl rfl⟩
  · rw [ite_eq_left (by simp [skipClean, isFlagE, h])]
    exact ⟨rfl, KLe.refl _, DLe.refl _ _, Or.inl rfl⟩

/-- **`if c { b }` with `c` known to be 0** changes nothing; the body is not checked. -/
theorem Acc1.skip {c : AExpr} {b : List ACode}
    (hc : c.ok C.L { ns := ns, K := K, D := D, clean := cl, flags := F } = true)
    (hs : c.stat K = some 0) : Acc1 C fs { ns := ns, K := K, D := D, clean := cl, flags := F }
      (.ifNZ c b) { ns := ns, K := K, D := D, clean := cl, flags := F } :=
  (Acc1.ifNZ_zero hc hs).weaken (SLe.skipS _ _ _)

/-- The state in which the body of an `if` starts knows at least what is known before it. -/
theorem SLe.bodyS (L : Layout) (S : SState) (c : AExpr) : SLe L S (Midfall.Ir.bodyS S c) := by
  unfold Midfall.Ir.bodyS
  split
  · exact ⟨rfl, KLe.refl _, DLe.refl _ _, Or.inl rfl⟩
  · exact SLe.refl L S

/-- **`if c { b }` whose body always leaves** (or reverts) changes nothing for the code after it.
    Hypothesis `hb`: the body has a triple with any bound for its normal end. -/
theorem Acc1V.ifLeave {S V : SState} {c : AExpr} {b : List ACode} (hc : c.ok C.L S = true)
    (hb : ∀ T, AccV C fs S b T V) : Acc1V C fs S (.ifNZ c b) S V := by
  -- Strategy: no state can be above every bound (its scope would have two values), so the body has
  -- no normal end; then one evaluation at `S`, by what is known of the condition.
  have hb' : ∀ T, AccV C fs (bodyS S c) b T V := fun T => (hb T).strengthen (SLe.bodyS _ _ _)
  obtain ⟨R, hR, -, hlv⟩ := hb' S _ (SLe.refl _ _)
  have hn : R.nx = none := by
    cases h : R.nx with
    | none => rfl
    | some Sn =>
        obtain ⟨R', hR', hnx, -⟩ := hb'
          { ns := "" :: Sn.ns, K := [], D := S.D, clean := false, flags := [] } _ (SLe.refl _ _)
        rw [hR] at hR'
        cases hR'
        rw [h] at hnx
        have := congrArg List.length (show Sn.ns = "" :: Sn.ns from hnx.ns)
        simp at this
  refine Acc1V.of_check ?_
  simp only [ACode.check]
  rw [ite_eq_right (by simp [hc])]
  have hB : exitBlock S.ns R = .ok ⟨none, R.lv⟩ := by simp only [exitBlock, hn]
  cases hs : c.stat S.K with
  | none =>
      simp only [hR, bindE_ok_eq, hB, joinO]
      exact ⟨_, rfl, SLe.skipS _ _ _, hlv⟩
  | some v =>
      dsimp only
      split
      · simp only [hR, bindE_ok_eq, hB]
        exact ⟨_, rfl, trivial, hlv⟩
      · exact ⟨_, rfl, SLe.skipS _ _ _, trivial⟩

/-- **A counted loop** whose head bounds are `⟨ys ++ ns, K j, D j, cl, F⟩`: `ys` are the names of
    the `init` block. Hypotheses: `herase` every iteration prints as the first; `hinit` the `init`
    block; `hcond` the condition is accepted and is statically `j < n`; `hbody`, `hpost` the two
    blocks of iteration `j`, with any bound `U j` between them; `hK`, `hF` what is left after the
    loop's scope. -/
theorem Acc1.loopS {n : Nat} {init : List ACode} {ce : AExpr} {post body : Nat → List ACode}
    {S : SState} (ys : List String) (K : Nat → List (String × U256)) (D : Nat → DSet)
    (U : Nat → SState) {K' : List (String × U256)}
    (herase : ∀ i, (SyntaxEq.stmtsBeq (emitL (body i)) (emitL (body 0)) &&
      SyntaxEq.stmtsBeq (emitL (post i)) (emitL (post 0))) = true)
    (hinit : Acc C fs S init { ns := ys ++ S.ns, K := K 0, D := D 0, clean := cl, flags := F })
    (hcond : ∀ j, j ≤ n → ce.ok C.L
        { ns := ys ++ S.ns, K := K j, D := D j, clean := cl, flags := F } = true ∧
      ce.stat (K j) = some (b2w (decide (j < n))))
    (hbody : ∀ j < n, Acc1 C fs { ns := ys ++ S.ns, K := K j, D := D j, clean := cl, flags := F }
        (.block (body j)) (U j))
    (hpost : ∀ j < n, Acc1 C fs (U j) (.block (post j))
        { ns := ys ++ S.ns, K := K (j + 1), D := D (j + 1), clean := cl, flags := F })
    (hK : KLe K' (scopeK S.ns (K n))) (hF : ∀ y ∈ F, y ∈ S.ns) :
    Acc1 C fs S (.forN n init ce post body)
      { ns := S.ns, K := K', D := D n, clean := cl, flags := F } := by
  obtain ⟨T', he, hle⟩ := sle_exit (L := C.L) (xs := ys) (D := D n) (cl := cl) (F := F) hK
    fun y hy => ⟨hy, hF y hy⟩
  refine
    (Acc1.forN (fun j => { ns := ys ++ S.ns, K := K j, D := D j, clean := cl, flags := F }) U herase
      hinit (fun j hj => ?_) ?_
    hbody hpost he).weaken hle
  · obtain ⟨h1, h2⟩ := hcond j (Nat.le_of_lt hj)
    exact ⟨h1, _, h2, by simp [hj, b2w]⟩
  · obtain ⟨h1, h2⟩ := hcond n (Nat.le_refl n)
    exact ⟨h1, by rw [h2]; simp [b2w]⟩

end Midfall.Proofs.Coverage
