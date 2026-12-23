import Midfall.Ir.Blocks.Accumulator
import Midfall.Proofs.Coverage.Sections.Acc.Rules

/-!
# Midfall.Proofs.Coverage.Sections.Acc.Decode: the decoders of a coordinate are accepted

## Purpose
The four helpers that read one coordinate of the accumulator from the public inputs:
`load_acc_coord_shifted`, `is_bls_p_minus_one`, `check_acc_coord_packing`, and `load_acc_coord`,
which calls the three. They touch no memory and make no flag call. Layer: coverage (SPEC §3, §11).

## Main definitions
* `shN`, `pmN`, `pkN`, `coN`: the scopes of the four helpers, parameters first.
* `DecTab C kind n`: **the four helpers are in the table**, for coordinates of `n` limbs.

## Main statements
* `shifted_ok`, `isPm1_ok`, `packing_ok`: the three inner helpers.
* `coord_ok`: **`load_acc_coord` is accepted**, given the table.

## Proof strategy
One tactic per statement (`Sections/Steps.lean`). Only two values are followed, because the loops
need them: the number of limbs `n`, and the limbs per word, 4. The number of bits of a limb is not
followed, so the conditions on shifts are unknown and both paths are checked. The count of the
packing check's loop is computed by the code, `div(add(n, 3), 4)`; `stat_coordWords` shows that it
is `coordWords n`, with `n + 3 < 2^256` against wrapping.

## Assumptions
None (kernel axioms only). `n + 3 < 2^256` is a hypothesis; the planner allows only `n = 7`.

## Not covered
What the decoders compute: that is the algebra's part. Here only that the code passes the check.

## References
SPEC §11; `docs/COVERAGE.md` §3; the builder `Midfall/Ir/Blocks/Accumulator.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.AccCheck
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

variable {C : Ctx} {fs : Option (List String)} {D : DSet}

/-! ### The three inner helpers -/

/-- The scope of `load_acc_coord_shifted`: its parameters, then its results. -/
def shN : List String := ["src", "bits", "n", "base", "limbs_per_word", "hi", "lo"]

/-- **`load_acc_coord_shifted` is accepted**, for every number of limbs `n`: the loop has `n` rounds
    because `n` is known. The slots `D` do not matter, no memory is read or written. -/
theorem shifted_ok (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true) (kind : AccKind) (n : Nat)
    (hn : n < 2 ^ 256) :
    Acc C fs { ns := shN, K := [("n", BitVec.ofNat 256 n)], D := D, clean := false, flags := [] }
      (toACodeL (accShiftedPF kind n).body)
      { ns := ["mask"] ++ shN, K := [("n", BitVec.ofNat 256 n)], D := D, clean := false,
        flags := [] } := by
  simp only [accShiftedPF, toACodeL, PCode.toACode, PExpr.toAExpr, shN, List.cons_append,
    List.nil_append]
  sletU
  refine Acc.cons
    (Acc1.loopS
      (S :=
      { ns := "mask" :: shN, K := [("n", BitVec.ofNat 256 n)], D := D, clean := false,
        flags := [] })
    ["i"] (fun j => [("i", BitVec.ofNat 256 j), ("n", BitVec.ofNat 256 n)]) (fun _ => D)
    (fun j =>
        { ns := "i" :: "mask" :: shN, K := [("i", BitVec.ofNat 256 j), ("n", BitVec.ofNat 256 n)],
          D := D, clean := false, flags := [] })
    (fun _ => by simp [stmtsBeq_refl]) ?_ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_)
    (fun j hj => ?_) ?_ (by simp)) (Acc.nil (SLe.refl _ _))
  -- the counter's start; the condition; the body; the counter's step; the end of the loop
  · unfold shN
    slet 0
    exact Acc.nil (SLe.refl _ _)
  · unfold shN; aok
  · exact stat_lt_iff (x := j) (y := n) (by ev) (by ev) (by omega) hn Iff.rfl
  · unfold shN
    apply Acc1.blockS ["shift", "limb", "packed"]
    · sletU
      sletU
      sletU
      step (Acc1.ifKeep [] (by aok) (by
        ssetU
        step (Acc1.ifKeep [] (by aok) (by
          ssetU
          exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
        exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
      step (Acc1.ifKeep [] (by aok) (by
        ssetU
        exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold shN
    apply Acc1.blockS []
    · sset (j + 1)
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold shN; kle []

/-- The scope of `is_bls_p_minus_one`. -/
def pmN : List String := ["hi", "lo", "yes"]

/-- **`is_bls_p_minus_one` is accepted**: one assignment. -/
theorem isPm1_ok (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true) :
    Acc C fs { ns := pmN, K := [], D := D, clean := false, flags := [] } (toACodeL accIsPm1PF.body)
      { ns := pmN, K := [], D := D, clean := false, flags := [] } := by
  simp only [accIsPm1PF, toACodeL, PCode.toACode, PExpr.toAExpr, pmN]
  ssetU
  exact Acc.nil (SLe.refl _ _)

/-- **The number of packed words, as the code computes it**: if `en` is known to be `n` and `el`
    to be 4, then `div(add(en, sub(el, 1)), el)` is known to be `coordWords n`. Hypothesis `hn`
    keeps the sum from wrapping. -/
theorem stat_coordWords {K : List (String × U256)} {en el : AExpr} {n : Nat}
    (h1 : en.stat K = some (BitVec.ofNat 256 n)) (h2 : el.stat K = some (BitVec.ofNat 256 4))
    (hn : n + 3 < 2 ^ 256) :
    (AExpr.op2 .div (.op2 .add en (.op2 .sub el (.lit 1))) el).stat K =
      some (BitVec.ofNat 256 (coordWords n)) := by
  have e : BitVec.ofNat 256 4 - BitVec.ofNat 256 1 = BitVec.ofNat 256 3 := by decide
  have e0 : ¬ BitVec.ofNat 256 4 = 0 := by decide
  have hd : BitVec.ofNat 256 (n + 3) / BitVec.ofNat 256 4 = BitVec.ofNat 256 (coordWords n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 256),
      Nat.mod_eq_of_lt (by simp only [coordWords, limbsPerWord]; omega)]
    simp only [coordWords, limbsPerWord]
  have ea : BitVec.ofNat 256 n + BitVec.ofNat 256 3 = BitVec.ofNat 256 (n + 3) :=
    (BitVec.ofNat_add n 3).symm
  simp only [AExpr.stat, h1, h2, Op2.eval, e, ea, e0, ite_false, hd]

/-- The scope of `check_acc_coord_packing`. -/
def pkN : List String := ["src", "bits", "n", "limbs_per_word", "ok"]

/-- **`check_acc_coord_packing` is accepted**: the loop's bound is the variable `coord_words`, which
    is known to be the annotated count `coordWords n` by `stat_coordWords`. -/
theorem packing_ok (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true) (n : Nat)
    (hn : n + 3 < 2 ^ 256) :
    Acc C fs
      { ns := pkN, K := [("n", BitVec.ofNat 256 n), ("limbs_per_word", BitVec.ofNat 256 4)], D := D,
        clean := false, flags := [] } (toACodeL (accPackingPF (coordWords n)).body)
      { ns := ["coord_words"] ++ pkN, K := [("coord_words", BitVec.ofNat 256 (coordWords n))],
        D := D, clean := false, flags := [] } := by
  have hw : coordWords n < 2 ^ 256 := by simp only [coordWords, limbsPerWord]; omega
  simp only [accPackingPF, toACodeL, PCode.toACode, PExpr.toAExpr, List.cons_append,
    List.nil_append]
  unfold pkN
  ssetU
  step (Acc1.letV (coordWords n) (by aok) (stat_coordWords (by ev) (by ev) hn) (by mem_ns)
    (by var_ok) (by mem_ns))
  refine Acc.cons
    (Acc1.loopS (S := { ns := "coord_words" :: pkN, K := _, D := D, clean := false, flags := [] })
    ["word_idx"] (fun j => [("word_idx", BitVec.ofNat 256 j),
      ("coord_words", BitVec.ofNat 256 (coordWords n))]) (fun _ => D)
    (fun j =>
        { ns := "word_idx" :: "coord_words" :: pkN,
          K := [("word_idx", BitVec.ofNat 256 j), ("coord_words", BitVec.ofNat 256 (coordWords n))],
          D := D, clean := false, flags := [] })
    (fun _ => by simp [stmtsBeq_refl]) ?_ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_)
    (fun j hj => ?_) ?_ (by simp)) (Acc.nil (SLe.refl _ _))
  · unfold pkN
    slet 0
    exact Acc.nil ⟨rfl, by kle [], DLe.refl _ _, FLe.refl _⟩
  · unfold pkN; aok
  · exact stat_lt_iff (x := j) (y := coordWords n) (by ev) (by ev) (by omega) hw Iff.rfl
  · unfold pkN
    apply Acc1.blockS ["used_bits", "limbs_in_word", "remaining"]
    · sletU
      sletU
      step (Acc1.ifKeep [] (by aok) (by
        ssetU
        exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
      sletU
      step (Acc1.ifKeep [] (by aok) (by
        ssetU
        exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold pkN
    apply Acc1.blockS []
    · sset (j + 1)
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold pkN; kle []

/-! ### A whole coordinate -/

/-- The scope of `load_acc_coord`. -/
def coN : List String := ["src", "bits", "n", "base", "limbs_per_word", "ok", "hi", "lo"]

/-- **The decoders of a coordinate are in the helper table**, for `n` limbs. A fact about the table
    of one contract; it holds because the contract prints them (`Midfall.Ir.accHelpersPF`). -/
structure DecTab (C : Ctx) (kind : AccKind) (n : Nat) : Prop where
  /-- `load_acc_coord_shifted`. -/
  shifted : C.F.lookup "load_acc_coord_shifted" = some (accShiftedPF kind n).sig.2
  /-- `is_bls_p_minus_one`. -/
  isPm1 : C.F.lookup "is_bls_p_minus_one" = some accIsPm1PF.sig.2
  /-- `check_acc_coord_packing`, annotated for the words of `n` limbs. -/
  packing : C.F.lookup "check_acc_coord_packing" = some (accPackingPF (coordWords n)).sig.2
  /-- `load_acc_coord`. -/
  coord : C.F.lookup "load_acc_coord" = some (accCoordPF kind n).sig.2

/-- **`load_acc_coord` is accepted**, for `n` limbs, if the three helpers it calls are in the table
    (`hF`). It knows `n` and the 4 limbs per word at the start, which its two loops need; nothing is
    known at its end. -/
theorem coord_ok (hv : ∀ y, y ≠ "vk" → C.L.varFree y = true) {kind : AccKind} {n : Nat}
    (hF : DecTab C kind n) (hn : n + 3 < 2 ^ 256) :
    Acc C fs
      { ns := coN, K := [("n", BitVec.ofNat 256 n), ("limbs_per_word", BitVec.ofNat 256 4)], D := D,
        clean := false, flags := [] } (toACodeL (accCoordPF kind n).body)
      { ns := ["was_p_minus_one"] ++ coN, K := [], D := D, clean := false, flags := [] } := by
  simp only [accCoordPF, toACodeL, PCode.toACode, PExpr.toAExpr, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil]
  unfold coN
  step (Acc1.callFn (accPackingPF (coordWords n)) ["coord_words"] [("n", BitVec.ofNat 256 n),
    ("limbs_per_word", BitVec.ofNat 256 4)] (K' := [("n", BitVec.ofNat 256 n),
    ("limbs_per_word", BitVec.ofNat 256 4)]) (F' := []) hF.packing
    (by simp [accPackingPF, toACodeL, PCode.toACode, noFlagL, ACode.noFlag])
    (by simp [AExpr.ok]) rfl (by simp [accPackingPF]) hv (by simp [accPackingPF]) rfl (by simp)
    (by simp) (by simp only [accPackingPF, List.map_cons, List.map_nil]; kle [known, AExpr.stat])
    (packing_ok hv n hn) (KLe.refl _) (by simp [look_cons]) (by simp))
  step (Acc1.callFn (accShiftedPF kind n) ["mask"] [("n", BitVec.ofNat 256 n)] (K' := [])
    (F' := []) hF.shifted
    (by simp [accShiftedPF, toACodeL, PCode.toACode, noFlagL, ACode.noFlag])
    (by simp [AExpr.ok]) rfl (by simp [accShiftedPF]) hv (by simp [accShiftedPF]) rfl (by simp)
    (by simp) (by simp only [accShiftedPF, List.map_cons, List.map_nil]; kle [known, AExpr.stat])
    (shifted_ok hv kind n (by omega)) (by kle []) (by simp) (by simp))
  ssetU
  step (Acc1.callFn accIsPm1PF [] [] (K' := []) (F' := []) hF.isPm1 rfl
    (by simp [AExpr.ok]) rfl (by simp [accIsPm1PF]) hv (by simp [accIsPm1PF]) rfl (by simp)
    (by simp) (by kle []) (isPm1_ok hv) (by kle []) (by simp) (by simp))
  step (Acc1.ifKeep [] (by aok) (by
    ssetU
    ssetU
    exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
  step (Acc1.ifKeep ["next_lo"] (by aok) (by
    sletU
    ssetU
    ssetU
    exact Acc.nil (SLe.refl _ _)) (by kle []) (DLe.refl _ _))
  ssetU
  exact Acc.nil (SLe.refl _ _)

end Midfall.Proofs.Coverage.AccCheck
