import Midfall.Ir.Blocks.Opening
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Seq
import Midfall.Proofs.Lowering.Block
import Midfall.Proofs.Coverage.Flags

/-!
# Midfall.Proofs.Coverage.Blocks.Opening: the opening family is accepted

## Purpose
The acceptance triples (SPEC §5.8) of the opening family's blocks (`Midfall.Ir.Blocks.Opening`):
the `x4` powers and `v`, both variants and every number of point sets, and the `scalar_inv` call
site. Each triple is proved in the smallest helper table (the `x4` block calls no helper, so any
table), from a lower bound without flag information, with a post that is a function of the
pre-state (PLAN §3, decision 44). Next to each triple: its flag-freedom (`noFlag`) and its site
fact. Layer: coverage (SPEC §3, §11).

## Main definitions
* `hdN`, `pN`: the names the powers bind (the head name of the variant; `x4_pow_k … x4_pow_1`).
* `X4Pre`, `x4T`, `x4U`: the `x4` block's hypotheses, its bound after `k` powers, its post.
* `SiPre`, `siD`, `siPost`: the `scalar_inv` call site's hypotheses, slots and post.

## Main statements
* `mem_pN`, `pw_notin`: the power names are distinct, and distinct from the head name of either
  variant (by `idxName_inj`, `idxName_ne`).
* `x4_triple`: **the `x4` block is accepted, both variants, for every `nSets ≥ 1`**.
* `si_check`, `si_triple`: **the `scalar_inv` call site is accepted** (exactly; triple).
* `x4_noFlag`, `x4_sites`, `si_noFlag`, `si_sites`: flag-freedom and site facts.

## Proof strategy
The `x4` block is a sequence of `let`s and assignments, in four segments (`Acc.append`); each
statement by `Acc1.letE_low` or `Acc1.assign_low` into the bound `x4T`/`x4U`, which knows only
what `S` knew (`kle_scope`); the unrolled segments by `Acc.rangeMap`/`Acc.rangeFlat`, so the proof
is the same for every `nSets`. Side conditions are scope membership (`mem_pN`) and freshness (the
name kit of `Midfall.Ir.Names`). The call site is one exact evaluation of the check (`si_check`).

## Assumptions
`X4Pre`, `SiPre` (layout and start-state facts).

## References
SPEC §6, §8, §18.7 ("Unrolled blocks cost the same for every size"), §18.8; PLAN §3 decisions 44
and 46. Deployed contract lines 3181 (`scalar_inv`) and 3197–3213 (the `x4` block). Moved from the
slice (SPEC §18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-! ### The `x4` powers and `v` -/

/-- The first name the powers bind: `x4_pow_full` (truncated) or `x4_pow_0`. -/
abbrev hdN (trunc : Bool) : String := if trunc then "x4_pow_full" else pw 0

/-- The names `x4_pow_k … x4_pow_1`, innermost first. -/
def pN : Nat → List String
  | 0 => []
  | k + 1 => pw (k + 1) :: pN k

/-- Membership in `pN`: exactly the power names `x4_pow_j`, `0 < j ≤ k`. -/
theorem mem_pN {x : String} : ∀ {k}, x ∈ pN k ↔ ∃ j, 0 < j ∧ j ≤ k ∧ x = pw j
  -- Strategy: induction on `k`; the new name is `j = k + 1`.
  | 0 => by simp only [pN, List.not_mem_nil, false_iff]; omega
  | k + 1 => by
      simp only [pN, List.mem_cons, mem_pN]
      constructor
      · rintro (h | ⟨j, h0, hj, h⟩)
        · exact ⟨k + 1, by omega, Nat.le_refl _, h⟩
        · exact ⟨j, h0, by omega, h⟩
      · rintro ⟨j, h0, hj, h⟩
        by_cases hjk : j = k + 1
        · exact Or.inl (hjk ▸ h)
        · exact Or.inr ⟨j, h0, by omega, h⟩

/-- **A new power name is fresh**: `x4_pow_{k+1}` is none of the earlier power names, nor the head
    name of either variant. Used by `x4_triple` for each `let`. -/
theorem pw_notin {trunc : Bool} {k : Nat} : pw (k + 1) ∉ pN k ++ [hdN trunc] := by
  simp only [List.mem_append, mem_pN, List.mem_singleton, not_or]
  refine ⟨fun ⟨j, _, hj, h⟩ => by have := idxName_inj h; omega, ?_⟩
  cases trunc
  · exact fun h => by have := idxName_inj h; omega
  · exact idxName_ne (by decide) _

/-- What the `x4` block needs of its start state (every layout fact included). -/
structure X4Pre (L : Layout) (fA nSets : Nat) (S : SState) : Prop where
  /-- `x4` is in scope. -/
  x4 : "x4" ∈ S.ns
  /-- `r` is in scope. -/
  r : "r" ∈ S.ns
  /-- `Q_EVAL_CPTR` is in scope. -/
  q : "Q_EVAL_CPTR" ∈ S.ns
  /-- `v` is fresh. -/
  v : "v" ∉ S.ns
  /-- The power names are fresh. -/
  pw : ∀ k, pw k ∉ S.ns
  /-- `x4_pow_full` is fresh. -/
  full : "x4_pow_full" ∉ S.ns
  /-- At least one point set. -/
  n : 0 < nSets
  /-- `F_EVAL_MPTR` is the address of `fEval[0]`. -/
  fA : fA = L.addr .fEval 0
  /-- `fEval` has a word 0. -/
  f0 : 0 < (L.region .fEval).words
  /-- `fEval[0]` is meaningful. -/
  fD : S.D.has L .fEval 0 = true
  /-- The read-only region's address variable, if any, is called `vk`: the block does not assign
      it. -/
  rom : L.RomNamed .vk "vk"

/-- The lower bound after `k` powers, a function of the bound before the block. -/
def x4T (trunc : Bool) (S : SState) (k : Nat) : SState :=
  { ns := pN k ++ hdN trunc :: S.ns, K := scopeK S.ns S.K, D := S.D, clean := false, flags := [] }

/-- The lower bound after the `x4` block, a function of the bound before: the power names and
    `v` in scope, nothing new known. -/
def x4U (trunc : Bool) (S : SState) (nSets : Nat) : SState :=
  { ns := "v" :: (pN nSets ++ hdN trunc :: S.ns), K := scopeK S.ns S.K, D := S.D, clean := false,
    flags := [] }

/-- **The `x4` block is accepted, both variants, for every `nSets ≥ 1`** (a lower-bound triple,
    any helper table): from every state above `S`, the check accepts the block and ends above
    `x4U`.

    Hypotheses: `X4Pre` (`x4`, `r`, `Q_EVAL_CPTR` in scope; `v` and every power name fresh;
    `F_EVAL_MPTR` the address of a meaningful `fEval[0]`; `nSets ≥ 1`).

    What it does not say: anything about the values (`Midfall.Proofs.Algebra.x4_sem`).

    Used by the slice's composition (`Midfall.Examples.slP_triple`). -/
theorem x4_triple (L : Layout) (F : Fns) (nSets fA : Nat) (trunc : Bool)
    (fs : Option (List String)) (S : SState) (hP : X4Pre L fA nSets S) :
    Acc ⟨L, F⟩ fs S (toACodeL (x4BlockPC nSets trunc fA)) (x4U trunc S nSets) := by
  -- Strategy: segments by `Acc.cons`/`Acc.append`, each statement by `Acc1.letE_low` or
  -- `Acc1.assign_low` into `x4T`/`x4U`; the unrolled ones by `Acc.rangeMap`/`Acc.rangeFlat`.
  -- Side conditions: scope membership (`mem_pN`) and freshness (the name kit).
  -- (1) the powers; (2) `let v`; (3) the middle terms; (4) the last term.
  have hfr : ∀ k, pw (k + 1) ∉ pN k ++ hdN trunc :: S.ns := fun k h => by
    rw [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact pw_notin (trunc := trunc) (List.mem_append_left _ h)
    · exact pw_notin (trunc := trunc) (List.mem_append_right _ (List.mem_singleton.mpr h))
    · exact hP.pw _ h
  have hmem : ∀ j k, 0 < j → j ≤ k → pw j ∈ pN k ++ hdN trunc :: S.ns :=
    fun j k h0 hj => List.mem_append_left _ (mem_pN.mpr ⟨j, h0, hj, rfl⟩)
  have hvf : ∀ y, y ≠ "vk" → L.varFree y = true := fun _ => hP.rom.varFree
  have hpf : ∀ k, L.varFree (pw k) = true := fun k => hvf _ (idxName_ne (by decide) k)
  rw [x4BlockPC_toACode]
  refine Acc.strengthen
    (S0 := { ns := S.ns, K := scopeK S.ns S.K, D := S.D, clean := false, flags := [] }) ?_
    ⟨rfl, fun x v h => by rw [look_scopeK] at h; split at h <;> simp_all, DLe.refl _ _,
      FLe.of_bot rfl rfl⟩
  refine Acc.append (T1 := x4U trunc S nSets) (Acc.append (T1 := x4U trunc S nSets)
    (Acc.append (T1 := x4T trunc S nSets) ?_ ?_) ?_) ?_
  · -- (1)
    cases trunc
    · refine Acc.cons (T1 := x4T false S 0)
        (Acc1.letE_low rfl (hP.pw 0) (hpf 0) (kle_scope S (hP.pw 0) _))
        (Acc.rangeMap _ (x4T false S) nSets fun k _ => Acc1.letE_low ?_ (hfr k)
          (hpf _) (kle_scope S (hP.pw _) _))
      cases k with
      | zero => simp [AExpr.ok, x4T, hP.x4, hP.r]
      | succ k =>
          simp [AExpr.ok, x4T, hmem (k + 1) (k + 1) (by omega) (Nat.le_refl _), hP.x4, hP.r]
    · refine Acc.cons (T1 := x4T true S 0) (Acc1.letE_low rfl hP.full (hvf _ (by decide))
          (kle_scope S hP.full _))
        (Acc.rangeFlat _ (x4T true S) nSets fun k _ => Acc.cons
          (Acc1.assign_low (by simp [AExpr.ok, x4T, hP.x4, hP.r]) (by simp [x4T])
            (hvf _ (by decide)) (kle_scope S hP.full _))
          (Acc.cons (Acc1.letE_low (by simp [AExpr.ok, x4T]) (hfr k)
            (hpf _) (kle_scope S (hP.pw _) _)) (Acc.nil (SLe.refl _ _))))
  · -- (2)
    refine Acc.cons (Acc1.letE_low (by simp [AExpr.ok, x4T, hP.q]) ?_ (hvf _ (by decide))
      (kle_scope S hP.v _))
      (Acc.nil (SLe.refl _ _))
    have hvp : ∀ j, pw j ≠ "v" := fun j => idxName_ne (by decide) j
    simp only [x4T, List.mem_append, List.mem_cons, mem_pN, not_or]
    refine ⟨fun ⟨j, _, _, h⟩ => hvp j h.symm, ?_, hP.v⟩
    cases trunc
    · exact fun h => hvp 0 h.symm
    · decide
  · -- (3)
    exact Acc.rangeMap _ (fun _ => x4U trunc S nSets) (nSets - 1) fun k hk =>
      Acc1.assign_low (by simp [AExpr.ok, x4U, hmem (k + 1) nSets (by omega) (by omega), hP.r,
        hP.q]) (by simp [x4U]) (hvf _ (by decide)) (kle_scope S hP.v _)
  · -- (4)
    refine Acc.cons (Acc1.assign_low ?_ (by simp [x4U]) (hvf _ (by decide))
      (kle_scope S hP.v _))
      (Acc.nil (SLe.refl _ _))
    simp [AExpr.ok, AExpr.stat, x4U, hmem nSets nSets hP.n (Nat.le_refl _), hP.r, hP.fA,
      slotOk, hP.f0, hP.fD]

/-- The `x4` block makes no flag call (for `Acc.clean`). -/
theorem x4_noFlag (nSets : Nat) (trunc : Bool) (fA : Nat) :
    noFlagL (toACodeL (x4BlockPC nSets trunc fA)) = true := by
  -- Strategy: the erasure's segments by `noFlagL_append`; the unrolled ones by
  -- `noFlagL_rangeMap`/`noFlagL_flatMap` (each statement is a `let` or an assignment).
  rw [x4BlockPC_toACode, noFlagL_append, noFlagL_append, noFlagL_append,
    noFlagL_rangeMap _ (fun _ => rfl)]
  cases trunc
  · simp only [x4Pows, Bool.false_eq_true, ite_false]
    rw [show ∀ c cs, noFlagL (c :: cs) = (c.noFlag && noFlagL cs) from fun _ _ => rfl,
      noFlagL_rangeMap _ (fun _ => rfl)]; rfl
  · simp only [x4Pows, ite_true]
    rw [show ∀ c cs, noFlagL (c :: cs) = (c.noFlag && noFlagL cs) from fun _ _ => rfl,
      noFlagL_flatMap _ (fun _ => rfl)]; rfl

/-- The `x4` block has no call site (its counter is unchanged), for the lowering. -/
theorem x4_sites (nSets : Nat) (trunc : Bool) (fA m : Nat) :
    sitesL (toACodeL (x4BlockPC nSets trunc fA)) m = some m := by
  -- Strategy: the erasure's segments by `sitesL_append`; the unrolled ones by
  -- `sitesL_rangeMap`/`sitesL_rangeFlat` (no statement is a call).
  rw [x4BlockPC_toACode]
  cases trunc <;> simp only [x4Pows, sitesL_append, sitesL, ACode.sites, ite_true,
    Bool.false_eq_true, ite_false, Option.bind_some,
    sitesL_rangeMap (fun k => vTerm (qEval (k + 1)) (k + 1)) (fun _ _ => rfl),
    sitesL_rangeMap (fun k => ACode.letE (pw (k + 1)) (amm (av (pw k)) (av "x4")))
      (fun _ _ => rfl),
    sitesL_rangeFlat (fun k => [ACode.assign "x4_pow_full" (amm (av "x4_pow_full") (av "x4")),
      .letE (pw (k + 1)) (.op2 .and (av "x4_pow_full") (al mask128))]) (fun _ _ => rfl)] <;> rfl

/-! ### The `scalar_inv` call site -/

/-- What the `scalar_inv` call site `let y := scalar_inv(x)` needs of its start state. -/
structure SiPre (L : Layout) (y x : String) (S : SState) (A : Nat := 0x2600) : Prop where
  /-- The result is not bound to the key's address variable. -/
  yk : y ≠ "vk"
  /-- The argument is in scope. -/
  x : x ∈ S.ns
  /-- The result name is fresh. -/
  y : y ∉ S.ns
  /-- The modexp frame `fr` is at `A`, the address printed in `scalar_inv`. -/
  base : (L.region .fr).base = A
  /-- The frame has 6 words. -/
  words : 6 ≤ (L.region .fr).words
  /-- The read-only region, if any, and its address variable are called `vk`: the call writes
      `fr`, not that region. -/
  rom : L.RomNamed .vk "vk"

/-- The slots after the helper: the six frame words, then the answer word. -/
def siD (L : Layout) (D : DSet) : DSet :=
  ((((((D.write L .fr 0 1).write L .fr 1 1).write L .fr 2 1).write L .fr 3 1).write L .fr 4
      1).write L .fr 5 1).write L .fr 0 1

/-- **The check of the `scalar_inv` call site, exactly**, from a state without flag information
    that does not know the argument (if it knew it, the zero test would be decided statically).
    Used by `si_triple`. -/
theorem si_check (L : Layout) (y x : String) (s : Nat) (fs : Option (List String)) (S : SState)
    {A : Nat} (hc : S.clean = false) (hf : S.flags = []) (hK : look S.K x = none)
    (hP : SiPre L y x S A) :
    (siCallPC y x s A).toACode.check (siC L A) fs S = .ok
      ⟨some
        { ns := y :: S.ns, K := S.K.filter (fun p => !decide (p.1 = y)), D := siD L S.D,
          clean := false, flags := [] }, none⟩ := by
  -- Strategy: as `sq_check`: the slot facts (`hD6`, `hW0`, by `slots`) and the addresses (`ha`)
  -- as rewrite facts; `simp` evaluates the instance.
  obtain ⟨hyk, hv, hy, hb, hw, hR⟩ := hP
  have hvf : ∀ z, z ≠ "vk" → L.varFree z = true := fun _ => hR.varFree
  have hro : L.isRom .fr = false := hR.isRom (by decide)
  have hs : ∀ i, i < 6 → slotOk L .fr i = true := fun i hi => by simp [slotOk]; omega
  have ha : ∀ i, BitVec.ofNat 256 (L.addr .fr i) =
      BitVec.ofNat 256 A + BitVec.ofNat 256 (32 * i) := by
    intro i; simp [Layout.addr, hb, BitVec.ofNat_add]
  have hD6 : ∀ x < 6, DSet.has L (DSet.write L (DSet.write L (DSet.write L (DSet.write L
      (DSet.write L (DSet.write L S.D .fr 0 1) .fr 1 1) .fr 2 1) .fr 3 1) .fr 4 1) .fr 5 1)
      .fr x = true := by
    intro x hx; slots [hb]
  have hW0 : ∀ D : DSet, DSet.has L (DSet.write L D .fr 0 1) .fr 0 = true := by
    intro D; simp [DSet.has_write_iff]
  have hw1 : 1 ≤ (L.region .fr).words := by omega
  simp only [siCallPC, PCode.toACode, ACode.check, siC, List.map, PExpr.toAExpr]
  rw [show List.lookup "scalar_inv" [siSig A] = some (siSig A).2 from rfl]
  simp only [si_erase]
  rw [show (siSig A).2 = ⟨["x"], ["inv"], (siSig A).2.body⟩ from rfl]
  simp [hy, hvf, hyk]
  simp (config := {decide := true}) [siI, checkL, ACode.check, AExpr.ok, AExpr.stat, fnStart,
    known, kset, look_cons, bindE, atE, exitBlock, exitTo, joinO, Except.map, Op2.eval, callClean,
    callFlags, retFlags, setFlag, isFlagE, noFlagL, ACode.noFlag, paramFlags, hc, hf, ha, hs, ioOk,
    CallIO.lenE, CallIO.after, cio, skipS, skipClean, hw, hK, hw1, eq_true hD6, hD6 0 (by decide),
    hW0, hv, siD, hvf, hro]

/-- The lower bound after the `scalar_inv` call site: `y` in scope, every known value but `x`'s
    and `y`'s, and the frame written over the slots of `S`. -/
def siPost (L : Layout) (y x : String) (S : SState) : SState :=
  { ns := y :: S.ns, K := kset (kset S.K x none) y none, D := S.D.write L .fr 0 6, clean := false,
    flags := [] }

/-- **The `scalar_inv` call site is accepted** (a lower-bound triple, smallest table): from every
    state above `S`, the check accepts `let y := scalar_inv(x)` and ends above `siPost`.

    Hypotheses: `SiPre` (`x` in scope, `y` fresh, the frame at the printed address with six
    words).

    What it does not say: anything about the value (`Midfall.Proofs.Algebra.si_sem`).

    Used by the slice's composition (`Midfall.Examples.slP_triple`). -/
theorem si_triple (L : Layout) (y x : String) (s : Nat) (fs : Option (List String)) (S : SState)
    {A : Nat} (hP : SiPre L y x S A) :
    Acc1 (siC L A) fs S (siCallPC y x s A).toACode (siPost L y x S) := by
  -- Strategy: `si_check` from `S` with `x`'s value forgotten (below `S`), lifted by
  -- `Acc1.of_check`; the exact result is above `siPost` (values by `look_filter_ne`, slots by
  -- `slots`).
  have hT : SLe L { ns := S.ns, K := kset S.K x none, D := S.D, clean := false, flags := [] } S :=
    ⟨rfl, fun z w h => by rw [look_kset] at h; split at h <;> simp_all, DLe.refl _ _,
      FLe.of_bot rfl rfl⟩
  refine Acc1.strengthen (Acc1.of_check ⟨_, si_check L y x s fs
    { ns := S.ns, K := kset S.K x none, D := S.D, clean := false, flags := [] } rfl rfl
      (by simp [look_kset])
    ⟨hP.yk, hP.x, hP.y, hP.base, hP.words, hP.rom⟩, rfl,
    ⟨rfl, fun z w h => ?_, ?_, FLe.of_bot rfl rfl⟩⟩) hT
  · simp only [siPost, look_kset] at h
    split at h
    · cases h
    · rename_i hy
      split at h
      · cases h
      · rename_i hv
        show look ((kset S.K x none).filter fun p => !decide (p.1 = y)) z = some w
        rw [show (fun p : String × U256 => !decide (p.1 = y)) = (fun p => decide (p.1 ≠ y)) from
          by funext p; simp, look_filter_ne, ite_eq_right hy, look_kset, ite_eq_right hv]
        exact h
  · have hb := hP.base
    slots [siD, siPost, siC]

/-- The `scalar_inv` call site runs no flag call (for `Acc.clean`): its
    failures revert at once (`callRevert`). -/
theorem si_noFlag (y x : String) (s A : Nat) : (siCallPC y x s A).toACode.noFlag = true := by
  simp [siCallPC, PCode.toACode, ACode.noFlag, noFlagL, siI]

/-- The `scalar_inv` call site holds one precompile call site, numbered `s`: the site pass from
    `s` ends at `s + 1`. -/
theorem si_sites (y x : String) (s A : Nat) :
    (siCallPC y x s A).toACode.sites s = some (s + 1) := by
  simp [siCallPC, PCode.toACode, ACode.sites, sitesL, siI]

end Midfall.Proofs.Coverage
