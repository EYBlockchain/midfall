import Midfall.Proofs.Coverage.Sections.Acc.Scratch

/-!
# Midfall.Proofs.Coverage.Sections.Acc.Validate: the accumulator's validator is accepted

## Purpose
`validate_public_accumulator` decodes the two points of the accumulator, multiplies each by its
scalar, and returns whether all of it succeeded. Its body passes the check for both encodings, if
there is no scalar for a fixed base. Layer: coverage (SPEC §3, §11).

## Main definitions
* `vaN`, `vbN`, `vcN`: the scope after the left point, after the right point, at the end.
* `vaK`: what is known once the scratch's address is set.

## Main statements
* `setup_ok`: the sizes, the pointers and the left point. `lhs_ok`: its multiplication.
* `rhsLoad_ok`, `rhsPair_ok`, `rhsMsm_ok`: the right point, its pair, its multiplication.
* `validate_ok`: **the whole body**, for a plan without tail.

## Proof strategy
In the order of the code. The validator starts with no failure untested, so the first
multiplication may be made. After it `out` is a flag and the state is not clean; `out` stays a flag
through `out := and(out, rhs_ok)`, and the second multiplication is under `if out`, so it is
accepted too. Its length is the variable `acc_msm_len`, the difference of two pointers; both are
known, so it is known to be `0xa0`. The two encodings differ in names and in a few statements: each
lemma that sees them is proved for the one and for the other by the same tactics.

## Assumptions
None (kernel axioms only).

## Not covered
An accumulator with scalars for fixed bases (`P.tail ≠ []`). The number of pairs then depends on
which scalars are 0, so the pointer is not known at check time. The planner refuses such an input
(PLAN §3, decision 81).

## References
SPEC §11; `docs/COVERAGE.md` §3; the builder `Midfall/Ir/Blocks/Accumulator.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.AccCheck
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

variable {C : Ctx} {m : MainMap} {fs : Option (List String)}

/-- The validator's own names after the left point is loaded, innermost first; then its scope. -/
def vaN (kind : AccKind) : List String :=
  ptR kind "lhs" ++ ["lhs_scalar_ptr", "acc_instance_ptr", "point_words", "coord_words",
    "limbs_per_word", "limb_base", "n", "bits", "success", "r", "out"]

/-- **The first part of the validator**: the sizes, the pointers, and the left point. `hF`, `hP`:
    the decoders are in the table. Afterwards the number of limbs is known, and no failure is
    untested. -/
theorem setup_ok (h : IsMain C.L m) (hm : m.ok = true) {P : AccPlan} (hA : AccAt C.L P)
    (hl : P.limbs + 3 < 2 ^ 256) (hF : DecTab C P.kind P.limbs)
    (hP : C.F.lookup "load_acc_point" = some (accPointPF P.kind P.limbs P.lhs.ix).sig.2) :
    Acc C fs
      { ns := ["success", "r", "out"], K := [], D := persD C.L false, clean := true, flags := [] }
      (toACodeL (accSetupPC P))
      { ns := vaN P.kind, K := [("n", BitVec.ofNat 256 P.limbs)], D := persD C.L false,
        clean := true, flags := [] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  obtain ⟨hla, hlw⟩ := And.intro hA.la hA.lw
  have ea : (P.lhs.e.toAExpr).stat [("n", BitVec.ofNat 256 P.limbs)] =
      some (BitVec.ofNat 256 (C.L.addr .data P.lhs.ix)) := by
    rw [← hla]; rfl
  rw [accSetupPC, toACodeL_append]
  refine Acc.append
    (T1 :=
      { ns := ["lhs_scalar_ptr", "acc_instance_ptr", "point_words", "coord_words",
          "limbs_per_word", "limb_base", "n", "bits", "success", "r", "out"],
        K := [("n", BitVec.ofNat 256 P.limbs)], D := persD C.L false, clean := true,
        flags := [] }) ?_ ?_
  · cases hk : P.kind <;> simp only [toACodeL, PCode.toACode, PExpr.toAExpr]
    all_goals
      ssetU
      sletU
      slet P.limbs
      sletU
      sletU
      sletU
      sletU
      sletU
      sletU
      exact Acc.nil (SLe.refl _ _)
  · have key := point_call h hm hF hP hl hlw (fs := fs) (side := "lhs") (Or.inl rfl) (cl := true)
      (F := []) (ns := ["lhs_scalar_ptr", "acc_instance_ptr", "point_words", "coord_words",
        "limbs_per_word", "limb_base", "n", "bits", "success", "r", "out"])
      (K := [("n", BitVec.ofNat 256 P.limbs)]) (a := P.lhs.e.toAExpr)
      (b := .var "acc_instance_ptr") rfl (ok_var (by simp)) (by simp)
      (by cases P.kind <;> simp [ptR, look_cons]) ea rfl
    simp only [accLoadPC, toACodeL, PCode.toACode]
    refine Acc.cons key ?_
    cases hk : P.kind <;> simp only [vaN, ptR, List.cons_append, List.nil_append, PExpr.toAExpr,
      show "lhs" ++ "_ok" = "lhs_ok" from rfl, show "lhs" ++ "_is_id" = "lhs_is_id" from rfl]
    all_goals
      ssetU
      exact Acc.nil (SLe.refl _ _)

/-- What is known once the scratch's address is set. -/
abbrev vaK (L : Layout) (P : AccPlan) : List (String × U256) :=
  [("acc_scratch", BitVec.ofNat 256 (L.addr .inv P.scratchIx)),
   ("n", BitVec.ofNat 256 P.limbs)]

/-- **The left point's multiplication**, with the call number `s`: it starts clean and leaves the
    flag `out` untested. -/
theorem lhs_ok (h : IsMain C.L m) (hm : m.ok = true) {P : AccPlan} (hA : AccAt C.L P) (s : Nat) :
    Acc1 C fs
      { ns := "acc_scratch" :: vaN P.kind, K := vaK C.L P, D := persD C.L false, clean := true,
        flags := [] }
      (accLhsMsmPC P s).toACode
      { ns := "acc_scratch" :: vaN P.kind, K := vaK C.L P, D := persD C.L false, clean := false,
        flags := ["out"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  cases hk : P.kind <;>
    simp only [accLhsMsmPC, hk, vaN, ptR, PCode.toACode, toACodeL, List.cons_append,
      List.nil_append, PExpr.toAExpr, show "lhs" ++ "_ok" = "lhs_ok" from rfl,
      show "lhs" ++ "_is_id" = "lhs_is_id" from rfl]
  · apply Acc1.blockS ["lhs_scalar"]
    · sletU
      step (Acc1.popS (ok_var (by simp)))
      refine pair_ok h hm (by simp) (by simp) rfl hA.la hA.lw hA.scw (Acc.cons
        (msm_ok h hm (Or.inl rfl) (by simp) (by simp) rfl rfl (by kle []) hA.la hA.lw hA.scw
          (Or.inl rfl)) (Acc.nil (SLe.refl _ _)))
    · kle []
    · simp
  · apply Acc1.blockS ["lhs_scalar"]
    · sletU
      refine pair_ok h hm (by simp) (by simp) rfl hA.la hA.lw hA.scw (Acc.cons
        (msm_ok h hm (Or.inl rfl) (by simp) (by simp) rfl rfl (by kle []) hA.la hA.lw hA.scw
          (Or.inl rfl)) (Acc.nil (SLe.refl _ _)))
    · kle []
    · simp

/-- The validator's scope after the right point is loaded. -/
def vbN (kind : AccKind) : List String :=
  ptR kind "rhs" ++ (match kind with
    | .pointPair => ["rhs_instance_ptr"]
    | .pointAndScalar => ["rhs_scalar_ptr", "rhs_instance_ptr"]) ++ "acc_scratch" :: vaN kind

/-- **The right point**: decoded, and its result added to `out`, which stays a flag. `hP`: the
    point's decoder is in the table, here with the annotation of the right slot. -/
theorem rhsLoad_ok (h : IsMain C.L m) (hm : m.ok = true) {P : AccPlan} (hA : AccAt C.L P)
    (hl : P.limbs + 3 < 2 ^ 256) (hF : DecTab C P.kind P.limbs)
    (hP : C.F.lookup "load_acc_point" = some (accPointPF P.kind P.limbs P.rhs.ix).sig.2) :
    Acc C fs
      { ns := "acc_scratch" :: vaN P.kind, K := vaK C.L P, D := persD C.L false, clean := false,
        flags := ["out"] }
      (toACodeL (accRhsPC P))
        { ns := vbN P.kind, K := vaK C.L P, D := persD C.L false, clean := false,
          flags := ["out"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have ea : (P.rhs.e.toAExpr).stat (vaK C.L P) =
      some (BitVec.ofNat 256 (C.L.addr .data P.rhs.ix)) := by
    rw [← hA.ra]; rfl
  have key : ∀ ns : List String, "rhs_instance_ptr" ∈ ns →
      (∀ x ∈ ["bits", "n", "limb_base"], x ∈ ns) → (∀ x ∈ ptR P.kind "rhs", x ∉ ns) → _ :=
    fun ns h1 h2 h3 =>
    point_call h hm hF hP hl hA.rw (fs := fs) (side := "rhs") (Or.inr rfl) (cl := false)
      (F := ["out"]) (ns := ns) (K := vaK C.L P) (a := P.rhs.e.toAExpr)
      (b := .var "rhs_instance_ptr") rfl (ok_var h1) h2
      (fun x hx => ⟨h3 x hx, by revert x; cases P.kind <;> simp [ptR],
        by revert x; cases P.kind <;> simp [ptR, look_cons]⟩) ea rfl
  rw [accRhsPC, toACodeL_append]
  revert hF hP key
  cases hk : P.kind <;> intro hF hP key <;>
    simp only [toACodeL, PCode.toACode, PExpr.toAExpr, accLoadPC, hk, List.cons_append,
      List.nil_append, vbN, vaN, ptR, show "lhs" ++ "_ok" = "lhs_ok" from rfl,
      show "lhs" ++ "_is_id" = "lhs_is_id" from rfl, show "rhs" ++ "_ok" = "rhs_ok" from rfl,
      show "rhs" ++ "_is_id" = "rhs_is_id" from rfl] at key ⊢
  · sletU
    sletU
    refine Acc.cons (key _ (by simp) (by simp) (by simp)) ?_
    ssetU
    exact Acc.nil (SLe.refl _ _)
  · sletU
    refine Acc.cons (key _ (by simp) (by simp) (by simp)) ?_
    ssetU
    exact Acc.nil (SLe.refl _ _)

/-- **The pair of the right side**: the point and its scalar go to the scratch, over those of the
    left side, and the pointer moves past them. -/
theorem rhsPair_ok (h : IsMain C.L m) (hm : m.ok = true) {P : AccPlan} (hA : AccAt C.L P) :
    Acc1 C fs
      { ns := "acc_pair_ptr" :: vbN P.kind,
        K := ("acc_pair_ptr", BitVec.ofNat 256 (C.L.addr .inv P.scratchIx)) :: vaK C.L P,
        D := persD C.L false, clean := false, flags := ["out"] } (accRhsPairPC P).toACode
      { ns := "acc_pair_ptr" :: vbN P.kind,
        K := ("acc_pair_ptr", BitVec.ofNat 256 (C.L.addr .inv P.scratchIx + 0xa0)) :: vaK C.L P,
        D := scrD C.L P.scratchIx 5, clean := false, flags := ["out"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  cases hk : P.kind <;>
    simp only [accRhsPairPC, hk, vbN, vaN, ptR, PCode.toACode, toACodeL, List.cons_append,
      List.nil_append, PExpr.toAExpr, nextPairPC, show "lhs" ++ "_ok" = "lhs_ok" from rfl,
      show "lhs" ++ "_is_id" = "lhs_is_id" from rfl, show "rhs" ++ "_ok" = "rhs_ok" from rfl,
      show "rhs" ++ "_is_id" = "rhs_is_id" from rfl]
  · apply Acc1.blockS ["rhs_scalar"]
    · sletU
      step (Acc1.popS (ok_var (by simp)))
      refine pair_ok h hm (by simp) (by simp) rfl hA.ra hA.rw hA.scw ?_
      sset (C.L.addr .inv P.scratchIx + 0xa0)
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · apply Acc1.blockS ["rhs_scalar"]
    · sletU
      refine pair_ok h hm (by simp) (by simp) rfl hA.ra hA.rw hA.scw ?_
      sset (C.L.addr .inv P.scratchIx + 0xa0)
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp

/-- The validator's scope at its end. -/
def vcN (kind : AccKind) : List String := "acc_msm_len" :: "acc_pair_ptr" :: vbN kind

/-- The validator's scope ends with its parameters and its result: what the end of the function
    leaves of it. -/
theorem vcN_eq (kind : AccKind) :
    vcN kind = (vcN kind).take ((vcN kind).length - 3) ++ ["success", "r", "out"] := by
  cases kind <;> rfl

/-- **The right side's multiplication**, without tail (`ht`): the length `acc_msm_len` is known to
    be that of one pair. The two guards, on the length and on `out`, add nothing to the bound. -/
theorem rhsMsm_ok (h : IsMain C.L m) (hm : m.ok = true) {P : AccPlan} (hA : AccAt C.L P)
    (ht : P.tail = []) (s : Nat) :
    Acc C fs
      { ns := "acc_pair_ptr" :: vbN P.kind,
        K := ("acc_pair_ptr", BitVec.ofNat 256 (C.L.addr .inv P.scratchIx + 0xa0)) :: vaK C.L P,
        D := scrD C.L P.scratchIx 5, clean := false, flags := ["out"] } (toACodeL (accRhsMsmPC P s))
      { ns := vcN P.kind, K := [], D := persD C.L false, clean := false, flags := ["out"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have m1 : "acc_scratch" ∈ vbN P.kind := by cases P.kind <;> simp [vbN]
  have m2 : "out" ∈ vbN P.kind := by cases P.kind <;> simp [vbN, vaN]
  have m4 : "n" ∈ vbN P.kind := by cases P.kind <;> simp [vbN, vaN]
  have m3 : "acc_msm_len" ∉ vbN P.kind := by cases P.kind <;> simp [vbN, vaN, ptR]
  simp only [accRhsMsmPC, ht, toACodeL, PCode.toACode, PExpr.toAExpr, vcN]
  step (Acc1.letV 0xa0 (by aok) (by ev) (by simp [m3]) (by var_ok) (by simp))
  have key := msm_ok (fs := fs) h hm (n := s) (g := P.rhs) (a := P.scratchIx)
    (ns := "acc_msm_len" :: "acc_pair_ptr" :: vbN P.kind) (cl := false) (F := ["out"])
    (K := ("acc_msm_len", BitVec.ofNat 256 0xa0) ::
      ("acc_pair_ptr", BitVec.ofNat 256 (C.L.addr .inv P.scratchIx + 0xa0)) :: vaK C.L P)
    (il := some (.var "acc_msm_len")) (Or.inr (by simp)) (by simp [m1]) (by simp [m2]) rfl rfl
    (by kle [m1, m4]) hA.ra hA.rw hA.scw (Or.inr ⟨_, rfl, by simp, rfl⟩)
  obtain ⟨T', he, hle⟩ := sle_exit (L := C.L) (ns := "acc_msm_len" :: "acc_pair_ptr" :: vbN P.kind)
    (xs := []) (D := persD C.L false) (cl := false) (F := ["out"]) (F' := ["out"]) (K' := [])
    (K := ("acc_msm_len", BitVec.ofNat 256 0xa0) ::
      ("acc_pair_ptr", BitVec.ofNat 256 (C.L.addr .inv P.scratchIx + 0xa0)) :: vaK C.L P)
    (fun _ _ hh => by cases hh) (by simp [m2])
  refine Acc.cons (Acc1.ifNZ (ok_var (by simp))
    ((Acc.cons key (Acc.nil (SLe.refl _ _))).strengthen (SLe.bodyS _ _ _)) he hle
    (SLe.trans ?_ (SLe.skipS _ _ _))) (Acc.nil (SLe.refl _ _))
  exact ⟨rfl, fun _ _ hh => (by cases hh), persD_scrD h hm hA.scw, FLe.refl _⟩

/-- **`validate_public_accumulator` is accepted**, for both encodings.
    * `hA`: the plan's addresses are words of the layout. `ht`: there is no scalar for a fixed base.
    * `hl`: the number of limbs does not wrap when 3 is added.
    * `hF`, `hP`: the decoders are in the table. The point's decoder is called with two slots, so
      `hP` is for every annotation; the printed function is the same for all.
    * `s`: the number of its first multiplication.
    It starts clean and ends with the flag `out` untested. -/
theorem validate_ok (h : IsMain C.L m) (hm : m.ok = true) {P : AccPlan} (hA : AccAt C.L P)
    (ht : P.tail = []) (hl : P.limbs + 3 < 2 ^ 256) (hF : DecTab C P.kind P.limbs)
    (hP : ∀ i, C.F.lookup "load_acc_point" = some (accPointPF P.kind P.limbs i).sig.2) (s : Nat) :
    Acc C fs
      { ns := ["success", "r", "out"], K := [], D := persD C.L false, clean := true, flags := [] }
      (accValidateI P s)
      { ns := vcN P.kind, K := [], D := persD C.L false, clean := false, flags := ["out"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have m1 : "acc_scratch" ∉ vaN P.kind := by cases P.kind <;> simp [vaN, ptR]
  have m2 : "acc_pair_ptr" ∉ vbN P.kind := by cases P.kind <;> simp [vbN, vaN, ptR]
  have m3 : "acc_scratch" ∈ vbN P.kind := by cases P.kind <;> simp [vbN]
  have htl : accTailsPC P = [] := by simp [accTailsPC, ht]
  simp only [accValidateI, accValidatePF, htl, toACodeL_append, List.append_assoc]
  refine (setup_ok h hm hA hl hF (hP _)).append ?_
  simp only [toACodeL, PCode.toACode, PExpr.toAExpr, List.cons_append, List.nil_append]
  refine Acc.cons
    (T1 :=
      { ns := "acc_scratch" :: vaN P.kind, K := vaK C.L P, D := persD C.L false, clean := true,
        flags := [] }) ?_ ?_
  · rw [hA.sc]
    exact Acc1.letV _ rfl rfl m1 (hv _ (by decide)) (by simp)
  refine Acc.cons (lhs_ok h hm hA s) ((rhsLoad_ok h hm hA hl hF (hP _)).append ?_)
  refine Acc.cons (Acc1.letV (C.L.addr .inv P.scratchIx) (ok_var m3) rfl m2 (hv _ (by decide))
    (by simp)) (Acc.cons (rhsPair_ok h hm hA) (rhsMsm_ok h hm hA ht _))

end Midfall.Proofs.Coverage.AccCheck
