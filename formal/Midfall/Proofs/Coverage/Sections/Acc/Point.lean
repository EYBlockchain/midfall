import Midfall.Proofs.Coverage.Sections.Acc.Decode

/-!
# Midfall.Proofs.Coverage.Sections.Acc.Point: the decoder of a point is accepted

## Purpose
`load_acc_point` reads the two coordinates of an accumulator's point and stores the point in four
words of `data`. It has two variants: with an identity flag (point and scalar) and without (point
pair). Both are accepted, for any slot of `data`. Layer: coverage (SPEC §3, §11).

## Main definitions
* `ptK`: what is known in the decoder. `coreN`, `ptX`: the names it declares.
* `ptR kind side`: the names that receive its results, for the side `lhs` or `rhs`.

## Main statements
* `coord_call`: a call of `load_acc_coord`.
* `core_ok`: the part both variants have in common.
* `point_ok`: **`load_acc_point` is accepted**, for both encodings.
* `point_call`: **its call**, from any bound with the slots of `persD`.

## Proof strategy
The words written are words of `data`, so the bound `persD` holds throughout
(`persD_write_data`). In the point-and-scalar variant the two branches on the identity flag each
end in the same bound (`Acc1.ifKeep`). `core_ok` is stated for any scope that has the names it uses
and not those it declares, because the variants differ in their scopes.

## Assumptions
None (kernel axioms only).

## Not covered
That the stored point is on the curve: the contract's multiplication tests it.

## References
SPEC §11; `docs/COVERAGE.md` §3; the builder `Midfall/Ir/Blocks/Accumulator.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.AccCheck
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

variable {C : Ctx} {m : MainMap}

/-- What is known in a point's decoder once its sizes are set: the destination, the number of limbs
    and the limbs per word. -/
abbrev ptK (L : Layout) (n i : Nat) : List (String × U256) :=
  [("limbs_per_word", BitVec.ofNat 256 4), ("dst", BitVec.ofNat 256 (L.addr .data i)),
   ("n", BitVec.ofNat 256 n)]

/-- **The call of `load_acc_coord`.** -/
theorem coord_call (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true) {kind : AccKind} {n : Nat}
    (hF : DecTab C kind n) (hn : n + 3 < 2 ^ 256) {fs : Option (List String)} {ns : List String}
    {D : DSet} {i : Nat} {a : AExpr} {x y z : String}
    (hin : ∀ x ∈ ["bits", "n", "base", "limbs_per_word"], x ∈ ns)
    (ha : a.ok C.L { ns := ns, K := ptK C.L n i, D := D, clean := false, flags := [] } = true)
    (hxyz : ∀ w ∈ [x, y, z], w ∉ ns ∧ w ≠ "vk" ∧ look (ptK C.L n i) w = none)
    (hnd : [x, y, z].Nodup) :
    Acc1 C fs { ns := ns, K := ptK C.L n i, D := D, clean := false, flags := [] }
      (.call true [x, y, z] "load_acc_coord"
        [a, .var "bits", .var "n", .var "base", .var "limbs_per_word"]
        (toACodeL (accCoordPF kind n).body))
      { ns := [x, y, z] ++ ns, K := ptK C.L n i, D := D, clean := false, flags := [] } := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at hin hxyz
  obtain ⟨h1, h2, h3, h4⟩ := hin
  obtain ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, ⟨z1, z2, z3⟩⟩ := hxyz
  refine Acc1.callFn (accCoordPF kind n) ["was_p_minus_one"] [("n", BitVec.ofNat 256 n),
    ("limbs_per_word", BitVec.ofNat 256 4)] (decl := true) hF.coord
    (by simp [accCoordPF, accShiftedPF, accPackingPF, accIsPm1PF, toACodeL, PCode.toACode, noFlagL,
      ACode.noFlag])
    (by simp [AExpr.ok, ha, h1, h2, h3, h4]) rfl (by simp [accCoordPF]) hv
    (by simp [accCoordPF, Ne.symm x2, Ne.symm y2, Ne.symm z2]) rfl hnd
    (by simp [x1, y1, z1]) ?_ (coord_ok hv hF hn) (KLe.refl _) (by simp [x3, y3, z3]) (by simp)
  simp only [accCoordPF, List.map_cons, List.map_nil]
  cases a.stat (ptK C.L n i) <;> kle [known, AExpr.stat]

/-- The names the common part of a point's decoder declares. -/
def coreN : List String :=
  ["decoded_zero", "y_ok", "y_hi", "y_lo", "x_ok", "x_hi", "x_lo"]

/-- **The common part of a point's decoder.** -/
theorem core_ok (h : IsMain C.L m) (hm : m.ok = true) {kind : AccKind} {n i : Nat}
    (hF : DecTab C kind n) (hn : n + 3 < 2 ^ 256) (hi : i + 4 ≤ (C.L.region .data).words)
    {fs : Option (List String)} {ns : List String} {ok2 : PExpr} {t : List Trivia}
    (hin : ∀ x ∈ ["dst", "src", "bits", "n", "base", "limbs_per_word", "coord_words", "ok"], x ∈ ns)
    (hout : ∀ x ∈ coreN, x ∉ ns)
    (hok : ∀ K D F, ok2.toAExpr.ok C.L
      { ns := ["y_ok", "y_hi", "y_lo", "x_ok", "x_hi", "x_lo"] ++ ns, K := K, D := D,
        clean := false, flags := F } = true) :
    Acc C fs { ns := ns, K := ptK C.L n i, D := persD C.L false, clean := false, flags := [] }
      (toACodeL (accPointCorePC kind n i ok2 t))
      { ns := coreN ++ ns, K := ptK C.L n i, D := persD C.L false, clean := false, flags := [] } :=
        by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have b1 := C.L.bounded .data
  simp only [coreN, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at hin hout
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hin
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hout
  simp only [accPointCorePC, toACodeL, PCode.toACode, PExpr.toAExpr, List.map_cons, List.map_nil]
  unfold coreN
  step (coord_call hv hF hn (by simp [*]) (by aok) (by simp [*, look_cons]) (by simp))
  step (coord_call hv hF hn (by simp [*]) (by aok) (by simp [*, look_cons]) (by simp))
  step (Acc1.setU (hok _ _ _) (by mem_ns) (by var_ok) (by simp) (by simp [look_cons]))
  sletU
  ssetU
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  sstore (persD_write_data h hm (by omega))
  exact Acc.nil (SLe.refl _ _)

/-- The names a point's decoder declares itself, by the encoding. -/
def ptX : AccKind → List String
  | .pointPair => coreN ++ ["coord_words", "limbs_per_word"]
  | .pointAndScalar => ["flag", "coord_words", "limbs_per_word"]

/-- **`load_acc_point` is accepted**, for both encodings. -/
theorem point_ok (h : IsMain C.L m) (hm : m.ok = true) {kind : AccKind} {n i : Nat}
    (hF : DecTab C kind n) (hn : n + 3 < 2 ^ 256) (hi : i + 4 ≤ (C.L.region .data).words)
    {fs : Option (List String)} :
    Acc C fs
      { ns := (accPointPF kind n i).params ++ (accPointPF kind n i).rets,
        K := [("dst", BitVec.ofNat 256 (C.L.addr .data i)), ("n", BitVec.ofNat 256 n)],
        D := persD C.L false, clean := false, flags := [] } (toACodeL (accPointPF kind n i).body)
      { ns := ptX kind ++ ((accPointPF kind n i).params ++ (accPointPF kind n i).rets),
        K := ptK C.L n i, D := persD C.L false, clean := false, flags := [] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have b1 := C.L.bounded .data
  cases kind
  case pointPair =>
    simp only [accPointPF, accPointWordsPC, List.cons_append, List.nil_append, ptX]
    rw [toACodeL, toACodeL]
    simp only [PCode.toACode, PExpr.toAExpr, limbsPerWord]
    slet 4
    sletU
    refine (core_ok h hm hF hn hi (ns := ["coord_words", "limbs_per_word", "dst", "src", "bits",
      "n", "base", "ok"]) (by simp) (by simp [coreN]) fun K D F => ?_).weaken ?_
    · simp [PExpr.toAExpr, AExpr.ok]
    · exact SLe.refl _ _
  case pointAndScalar =>
    simp only [accPointPF, accPointWordsPC, List.cons_append, List.nil_append, ptX]
    simp only [toACodeL, PCode.toACode, PExpr.toAExpr, limbsPerWord]
    slet 4
    sletU
    sletU
    ssetU
    ssetU
    refine Acc.cons (Acc1.ifKeep [] (by aok) (D1 := persD C.L false) (K1 := ptK C.L n i) ?_
      (by kle []) (DLe.refl _ _)) (Acc.cons (Acc1.ifKeep coreN (by aok)
        (core_ok h hm hF hn hi (by simp) (by simp [coreN]) fun K D F => by
          simp [PExpr.toAExpr, AExpr.ok]) (by kle []) (DLe.refl _ _)) (Acc.nil (SLe.refl _ _)))
    sstore (persD_write_data h hm (by omega))
    sstore (persD_write_data h hm (by omega))
    sstore (persD_write_data h hm (by omega))
    sstore (persD_write_data h hm (by omega))
    exact Acc.nil (SLe.refl _ _)

/-- The results of `load_acc_point` for one side, by the encoding. -/
def ptR (kind : AccKind) (side : String) : List String :=
  match kind with
  | .pointPair => [side ++ "_ok"]
  | .pointAndScalar => [side ++ "_ok", side ++ "_is_id"]

/-- A point's decoder makes no flag call. -/
theorem point_noFlag (kind : AccKind) (n i : Nat) :
    noFlagL (toACodeL (accPointPF kind n i).body) = true := by
  cases kind <;>
    simp [accPointPF, accPointWordsPC, accPointCorePC, accCoordPF, accShiftedPF, accPackingPF,
      accIsPm1PF, toACodeL, PCode.toACode, noFlagL, ACode.noFlag]

/-- **The call of `load_acc_point`** for one side. -/
theorem point_call (h : IsMain C.L m) (hm : m.ok = true) {kind : AccKind} {n i : Nat}
    (hF : DecTab C kind n) (hP : C.F.lookup "load_acc_point" = some (accPointPF kind n i).sig.2)
    (hn : n + 3 < 2 ^ 256) (hi : i + 4 ≤ (C.L.region .data).words)
    {fs : Option (List String)} {ns F : List String} {K : List (String × U256)} {cl : Bool}
    {side : String} {a b : AExpr} (hs : side = "lhs" ∨ side = "rhs")
    (ha : a.ok C.L { ns := ns, K := K, D := persD C.L false, clean := cl, flags := F } = true)
    (hb : b.ok C.L { ns := ns, K := K, D := persD C.L false, clean := cl, flags := F } = true)
    (hin : ∀ x ∈ ["bits", "n", "limb_base"], x ∈ ns)
    (hout : ∀ x ∈ ptR kind side, x ∉ ns ∧ x ∉ F ∧ look K x = none)
    (ea : a.stat K = some (BitVec.ofNat 256 (C.L.addr .data i)))
    (en : look K "n" = some (BitVec.ofNat 256 n)) :
    Acc1 C fs { ns := ns, K := K, D := persD C.L false, clean := cl, flags := F }
      (.call true (ptR kind side) "load_acc_point"
        [a, b, .var "bits", .var "n", .var "limb_base"] (toACodeL (accPointPF kind n i).body))
      { ns := ptR kind side ++ ns, K := K, D := persD C.L false, clean := cl, flags := F } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hin
  obtain ⟨h1, h2, h3⟩ := hin
  have hbo := point_ok h hm hF hn hi (fs := some ((accPointPF kind n i).params ++
    (accPointPF kind n i).rets))
  have hname : (accPointPF kind n i).name = "load_acc_point" := by cases kind <;> rfl
  rw [← hname]
  refine Acc1.callFn (accPointPF kind n i) (ptX kind) _ (decl := true) (by rw [hname]; exact hP)
    (point_noFlag _ _ _) (by simp [AExpr.ok, ha, hb, h1, h2, h3]) (by cases kind <;> rfl)
    (by cases kind <;> simp [accPointPF]) hv ?_ (by cases kind <;> rfl) ?_ ?_ ?_ hbo (KLe.refl _)
    (fun x hx => (hout x hx).2.2) fun y hy => ⟨hy, fun hx => (hout y hx).2.1 hy⟩
  · rcases hs with rfl | rfl <;> cases kind <;> simp [accPointPF, ptR]
  · rcases hs with rfl | rfl <;> cases kind <;> simp [ptR]
  · intro x hx
    simp [(hout x hx).1]
  · cases kind <;> simp only [accPointPF, List.map_cons, List.map_nil, ea] <;>
      cases b.stat K <;> cases h4 : look K "bits" <;> cases h5 : look K "limb_base" <;>
      kle [known, AExpr.stat, en, h4, h5, List.zip_cons_cons]

end Midfall.Proofs.Coverage.AccCheck
