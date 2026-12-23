import Midfall.Ir.Blocks.BatchInvert
import Midfall.Proofs.Coverage.Sections.Steps

/-!
# Midfall.Proofs.Coverage.Sections.BatchInvert: `batch_invert` is accepted

## Purpose
The helper that inverts a run of words of `data` with one modular exponentiation (Montgomery's
trick). The check accepts its body, annotated for a call on `f + 2` words from `data[i0]` with the
scratch at `inv[0]`, for every `f`, and accepts the call. The Lagrange section makes this call.
Layer: coverage (SPEC §3, §11).

## Main definitions
* `biNames`, `biK`: the function's scope and the known arguments; `biV`: the bound at its exits.
* `fwdN`, `fwdK`, `bwdN`, `bwdK`: scope and known values at the heads of the two loops.

## Main statements
* `fwd_loop`, `bwd_loop`: the two loops, for every number of rounds.
* `batch_ok`: **the body**: from the start of a clean call every exit is above `biV`.
* `batch_call`: **the call**: from a clean bound to one whose only flag is `success`.

## Proof strategy
One tactic per statement (`Sections.Steps`). The cursors have known values at every point: at the
head of round `t` of the forward loop `mptr` is the address of `data[i0 + 1 + t]` and `gp_mptr` that
of `inv[t]`, and the first `t` words of the scratch are written; the backward loop walks the same
words back. The body has two `leave`s that can run, each under a condition that is not known
(`Acc1V.ifLeave`), and three tests that are known to fail for two or more inputs (`Acc1.skip`), so
the path for one input is not checked here.

## Assumptions
The `f + 2` words are in `data`, and the scratch has `f + 6` words: `f` products and a frame of six.

## Not covered
A call with one input. The verifier never makes one: the Lagrange section inverts at least one
denominator and `x^n - 1`.

## References
`Midfall/Ir/Blocks/BatchInvert.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- The function scope of `batch_invert`: its parameters and its result. -/
def biNames : List String := ["success", "mptr_start", "mptr_end", "scratch_mptr", "r", "ret"]

/-- The arguments of `batch_invert` known at the call. -/
def biK (L : Layout) (i0 f : Nat) : List (String × U256) :=
  [("mptr_start", BitVec.ofNat 256 (L.addr .data i0)),
   ("mptr_end", BitVec.ofNat 256 (L.addr .data (i0 + f + 2))),
   ("scratch_mptr", BitVec.ofNat 256 (L.addr .inv 0)), ("r", BitVec.ofNat 256 frMod)]

/-- The bound at the exits of `batch_invert`: `data` is written, the result is a flag. -/
def biV (L : Layout) : SState :=
  { ns := biNames, K := [], D := persD L false, clean := false, flags := ["ret"] }

/-- The scope from the forward loop on. -/
def fwdN : List String := "mptr" :: "gp" :: "gp_mptr" :: "count_bytes" :: biNames

/-- What is known at the head of round `t` of the forward loop. -/
def fwdK (L : Layout) (i0 f t : Nat) : List (String × U256) :=
  ("mptr", BitVec.ofNat 256 (L.addr .data (i0 + 1 + t))) ::
  ("gp_mptr", BitVec.ofNat 256 (L.addr .inv t)) :: biK L i0 f

variable {C : Ctx} {m : MainMap}

/-- **The forward loop** is accepted: `f` rounds, each multiplies the next input into `gp` and
    stores the product in the scratch. Afterwards the first `f` words of the scratch are written and
    the two cursors are at `data[i0 + 1 + f]` and `inv[f]`. Used by `batch_ok`. -/
theorem fwd_loop (h : IsMain C.L m) (hm : m.ok = true) (f i0 : Nat)
    (hi : i0 + f + 2 ≤ (C.L.region .data).words) (hw : f + 6 ≤ (C.L.region .inv).words) :
    Acc1 C (some biNames)
      { ns := fwdN, K := fwdK C.L i0 f 0, D := invD C.L 0, clean := true, flags := [] }
      (.forN f [] (.op2 .lt (.var "mptr") (.op2 .sub (.var "mptr_end") (.lit 32))) (fun _ => [])
        fun t =>
        [.assign "gp" (.op3 .mulmod (.var "gp") (.load (.var "mptr") .data (i0 + 1 + t))
           (.var "r")),
         .store (.var "gp_mptr") .inv t (.var "gp"),
         .assign "mptr" (.op2 .add (.var "mptr") (.lit 32)),
         .assign "gp_mptr" (.op2 .add (.var "gp_mptr") (.lit 32))])
      { ns := fwdN, K := fwdK C.L i0 f f, D := invD C.L f, clean := true, flags := [] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  refine Acc1.loopS
    (S := { ns := fwdN, K := fwdK C.L i0 f 0, D := invD C.L 0, clean := true, flags := [] }) []
    (fwdK C.L i0 f)
    (invD C.L)
      (fun t =>
        { ns := fwdN, K := fwdK C.L i0 f (t + 1), D := invD C.L (t + 1), clean := true,
          flags := [] })
    (fun _ => by simp [emitL, ACode.emit, AExpr.toYul, stmtsBeq_refl]) (Acc.nil (SLe.refl _ _))
    (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_) (fun j hj => ?_) ?_ (by simp)
  · unfold fwdN fwdK biNames biK
    aok
  · unfold fwdK biK
    refine stat_lt_iff (x := C.L.addr .data (i0 + 1 + j)) (y := C.L.addr .data (i0 + 1 + f))
      ?_ ?_ ?_ ?_ ?_
    · ev
    · ev
    all_goals simp only [Layout.addr]; omega
  · unfold fwdN fwdK biNames biK
    apply Acc1.blockS []
    · ssetU
      sstore (invD_write (w' := j + 1) h hm (DLe.refl _ _) (by omega) (by omega) (by omega)
        (by omega))
      sset (C.L.addr .data (i0 + 1 + (j + 1)))
      sset (C.L.addr .inv (j + 1))
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold fwdN fwdK biNames biK
    apply Acc1.blockS []
    · exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold fwdN fwdK biNames biK
    kle []

/-- The scope of the backward loop. -/
def bwdN : List String := "second_mptr" :: "first_mptr" :: "all_inv" :: fwdN

/-- What is known at the head of round `t` of the backward loop. -/
def bwdK (L : Layout) (i0 f t : Nat) : List (String × U256) :=
  ("mptr", BitVec.ofNat 256 (L.addr .data (i0 + f + 1 - t))) ::
  ("gp_mptr", BitVec.ofNat 256 (L.addr .inv (f - t) - 32)) ::
  ("second_mptr", BitVec.ofNat 256 (L.addr .data (i0 + 1))) ::
  ("first_mptr", BitVec.ofNat 256 (L.addr .data i0)) :: biK L i0 f

/-- **The backward loop** is accepted: `f` rounds from the last input down to the third, each reads
    a product of the scratch and writes an inverse over its input. It runs after the precompile
    call, so the bound is not clean and has the flag `ret`. Used by `batch_ok`. -/
theorem bwd_loop (h : IsMain C.L m) (hm : m.ok = true) (f i0 : Nat)
    (hi : i0 + f + 2 ≤ (C.L.region .data).words) (hw : f + 6 ≤ (C.L.region .inv).words) :
    Acc1 C (some biNames)
      { ns := bwdN, K := bwdK C.L i0 f 0, D := invD C.L f, clean := false, flags := ["ret"] }
      (.forN f [] (.op2 .lt (.var "second_mptr") (.var "mptr")) (fun _ => []) fun t =>
        [.letE "inv" (.op3 .mulmod (.var "all_inv") (.load (.var "gp_mptr") .inv (f - 1 - t))
           (.var "r")),
         .assign "all_inv" (.op3 .mulmod (.var "all_inv")
           (.load (.var "mptr") .data (i0 + (f + 2 - 1) - t)) (.var "r")),
         .store (.var "mptr") .data (i0 + (f + 2 - 1) - t) (.var "inv"),
         .assign "mptr" (.op2 .sub (.var "mptr") (.lit 32)),
         .assign "gp_mptr" (.op2 .sub (.var "gp_mptr") (.lit 32))])
      { ns := bwdN, K := bwdK C.L i0 f f, D := invD C.L f, clean := false, flags := ["ret"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  refine Acc1.loopS
    (S := { ns := bwdN, K := bwdK C.L i0 f 0, D := invD C.L f, clean := false, flags := ["ret"] })
    [] (bwdK C.L i0 f)
    (fun _ => invD C.L f)
      (fun t =>
        { ns := bwdN, K := bwdK C.L i0 f (t + 1), D := invD C.L f, clean := false,
          flags := ["ret"] })
    (fun _ => by simp [emitL, ACode.emit, AExpr.toYul, stmtsBeq_refl]) (Acc.nil (SLe.refl _ _))
    (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_) (fun j hj => ?_) ?_ (by simp [bwdN, fwdN, biNames])
  · unfold bwdN fwdN bwdK biNames biK
    aok
  · unfold bwdK biK
    refine stat_lt_iff (x := C.L.addr .data (i0 + 1)) (y := C.L.addr .data (i0 + f + 1 - j))
      ?_ ?_ ?_ ?_ ?_
    · ev
    · ev
    all_goals simp only [Layout.addr]; omega
  · unfold bwdN fwdN bwdK biNames biK
    apply Acc1.blockS ["inv"]
    · sletU
      ssetU
      sstore (invD_write_data h hm (DLe.refl _ _) (by omega) (by omega))
      sset (C.L.addr .data (i0 + f + 1 - (j + 1)))
      sset (C.L.addr .inv (f - (j + 1)) - 32)
      exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold bwdN fwdN bwdK biNames biK
    apply Acc1.blockS []
    · exact Acc.nil (SLe.refl _ _)
    · kle []
    · simp
  · unfold bwdN fwdN bwdK biNames biK
    kle []

/-- **The body of `batch_invert` is accepted**, for a call on the `f + 2` words from `data[i0]`.
    Hypotheses `hi`, `hw`: the inputs are in `data`; the scratch has room for `f` products and the
    frame. It starts clean with its four last arguments known, and every exit is above `biV`: the
    slots of `persD` are kept, and `ret` is a flag.

    What it does not say: that the words are inverted (the algebra's part), or anything for a call
    from a state that is not clean. -/
theorem batch_ok (h : IsMain C.L m) (hm : m.ok = true) (f i0 s : Nat)
    (hi : i0 + f + 2 ≤ (C.L.region .data).words) (hw : f + 6 ≤ (C.L.region .inv).words) :
    AccV C (some biNames)
      { ns := biNames, K := biK C.L i0 f, D := persD C.L false, clean := true, flags := [] }
      (batchInvertI ⟨f + 2, .data, i0, .inv, 0, s⟩)
      { ns := "inv_second" :: "inv_first" :: bwdN, K := [], D := persD C.L false, clean := false,
        flags := ["ret"] } (biV C.L) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  have h0 : DLe C.L (invD C.L 0) (persD C.L false) := by
    intro r i hh
    rcases invD_elim hh with ⟨_, hh⟩ | hh
    · omega
    · exact hh
  have hex : ∀ {ns K D F}, DLe C.L (persD C.L false) D →
      SLe C.L (biV C.L)
        { ns := biNames, K := scopeK ns K, D := D, clean := true, flags := scopeF ns F } := fun
        hd =>
    ⟨rfl, KLe.of_forall (by simp [biV]), hd, Or.inl rfl⟩
  simp only [batchInvertI, batchInvertPF, toACodeL, PCode.toACode, PExpr.toAExpr, failLeavePC,
    modexpFramePC, batchFwdPC, batchBwdPC, PCallIO.toCallIO, BatchAt.fwd, List.cons_append,
    List.nil_append, Option.map_none, Nat.add_sub_cancel, Nat.zero_add]
  refine AccV.strengthen
    (S0 := { ns := biNames, K := biK C.L i0 f, D := invD C.L 0, clean := true, flags := [] }) ?_
    ⟨rfl, KLe.refl _, h0, Or.inl rfl⟩
  unfold biNames biK
  ssetU
  refine AccV.cons (Acc1V.ifLeave ?_ fun T => ?_) ?_
  · aok
  · exact AccV.cons (Acc1V.leave (xs := []) rfl (hex (persD_invD h hm (by omega))))
      (AccV.nil (SLe.refl _ _))
  step (Acc1.skip ?_ (stat_lt_zero (x := C.L.addr .data (i0 + f + 2)) (y := C.L.addr .data i0)
    ?_ ?_ ?_ ?_))
  · aok
  · ev
  · ev
  · simp only [Layout.addr]; omega
  · simp only [Layout.addr]; omega
  slet (32 * (f + 2))
  step (Acc1.skip ?_ (stat_iszero_zero (x := 32 * (f + 2)) ?_ ?_ ?_))
  · aok
  · ev
  · omega
  · omega
  step (Acc1.skip ?_ (stat_eq_zero (x := 32 * (f + 2)) (y := 32) ?_ ?_ ?_ ?_ ?_))
  · aok
  · ev
  · ev
  · omega
  · omega
  · omega
  slet (C.L.addr .inv 0)
  sletU
  slet (C.L.addr .data (i0 + 1))
  step ((fwd_loop h hm f i0 hi hw).strengthen
    ⟨rfl, by unfold fwdK biK; kle [], DLe.refl _ _, Or.inl rfl⟩)
  unfold fwdN fwdK biNames biK
  ssetU
  refine AccV.cons (Acc1V.ifLeave ?_ fun T => ?_) ?_
  · aok
  · ssetU
    exact AccV.cons (Acc1V.leave (xs := ["mptr", "gp", "gp_mptr", "count_bytes"]) rfl
      (hex (persD_invD h hm (by omega)))) (AccV.nil (SLe.refl _ _))
  sstore (invD_write (w' := f + 1) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  sstore (invD_write (w' := f + 2) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  sstore (invD_write (w' := f + 3) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  sstore (invD_write (w' := f + 4) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  sstore (invD_write (w' := f + 5) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  sstore (invD_write (w' := f + 6) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  scall (invD_write (w' := f + 6) h hm (DLe.refl _ _) (by omega) (by omega) (by omega) (by omega))
  sletU
  slet (C.L.addr .data i0)
  slet (C.L.addr .data (i0 + 1))
  sset (C.L.addr .inv f - 32)
  step ((bwd_loop h hm f i0 hi hw).strengthen ⟨rfl, by unfold bwdK biK; kle [],
    invD_mono h hm (by omega) (by omega), FLe.refl _⟩)
  unfold bwdN fwdN bwdK biNames biK
  sletU
  sletU
  sstore (invD_write_data h hm (DLe.refl _ _) (by omega) (by omega))
  sstore (invD_write_data h hm (DLe.refl _ _) (by omega) (by omega))
  exact AccV.nil ⟨rfl, KLe.of_forall (by simp), persD_invD h hm (by omega), FLe.refl _⟩

/-- **The call of `batch_invert`** on the `f + 2` words from `data[i0]`, with the scratch from the
    start of the inversion's region: accepted from a clean bound; afterwards `success` is the only
    flag. Hypotheses: the helper is in the table; the arguments are accepted, and all but the first
    have the values the instance is annotated for. -/
theorem batch_call (h : IsMain C.L m) (hm : m.ok = true) {fs : Option (List String)}
    {ns F : List String} {K : List (String × U256)} (f i0 s : Nat) {b : BatchAt}
    {a1 a2 a3 a4 a5 : AExpr} (hb : C.F.lookup "batch_invert" = some (batchInvertPF b).sig.2)
    (hi : i0 + f + 2 ≤ (C.L.region .data).words) (hw : f + 6 ≤ (C.L.region .inv).words)
    (hs : "success" ∈ ns) (hK : look K "success" = none)
    (h1 : a1.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (h2 : a2.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (h3 : a3.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (h4 : a4.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (h5 : a5.ok C.L { ns := ns, K := K, D := persD C.L false, clean := true, flags := F } = true)
    (e2 : a2.stat K = some (BitVec.ofNat 256 (C.L.addr .data i0)))
    (e3 : a3.stat K = some (BitVec.ofNat 256 (C.L.addr .data (i0 + f + 2))))
    (e4 : a4.stat K = some (BitVec.ofNat 256 (C.L.addr .inv 0)))
    (e5 : a5.stat K = some (BitVec.ofNat 256 frMod)) :
    Acc1 C fs { ns := ns, K := K, D := persD C.L false, clean := true, flags := F }
      (.call false ["success"] "batch_invert" [a1, a2, a3, a4, a5]
        (batchInvertI ⟨f + 2, .data, i0, .inv, 0, s⟩))
      { ns := ns, K := K, D := persD C.L false, clean := false, flags := ["success"] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hsig : (batchInvertPF b).sig.2 = ⟨["success", "mptr_start", "mptr_end", "scratch_mptr", "r"],
      ["ret"], emitL (batchInvertI ⟨f + 2, .data, i0, .inv, 0, s⟩)⟩ := rfl
  rw [hsig] at hb
  have hbo := batch_ok h hm f i0 s hi hw
  generalize hinst : batchInvertI ⟨f + 2, .data, i0, .inv, 0, s⟩ = inst at hb hbo ⊢
  refine
    (Acc1.call
      (S0 := { ns := biNames, K := biK C.L i0 f, D := persD C.L false, clean := true, flags := [] })
      (V := biV C.L)
    (T' := { ns := biNames, K := [], D := persD C.L false, clean := false, flags := ["ret"] }) hb ?_
      ?_ ?_ ?_
    (stmtsBeq_refl _) ?_ ?_ ?_ ?_ hbo ?_ ?_).weaken ?_
  · simp [h1, h2, h3, h4, h5]
  · rfl
  · simp
  · simp only [List.all_eq_true]
    intro y hy
    refine hv y fun e => ?_
    subst e
    simp at hy
  · rfl
  · simp
  · simp [hs]
  · refine ⟨rfl, ?_, DLe.refl _ _, Or.inl rfl⟩
    simp only [fnStart, List.map_cons, e2, e3, e4, e5]
    unfold biK
    cases a1.stat K <;> kle [List.zip_cons_cons, known]
  · exact exitTo_cons (xs := ["inv_second", "inv_first", "second_mptr", "first_mptr", "all_inv",
      "mptr", "gp", "gp_mptr", "count_bytes"]) rfl
  · exact SLe.refl _ _
  · refine ⟨rfl, KLe.kset_fresh none hK, DLe.refl _ _, ?_⟩
    cases hnf : noFlagL inst
    · exact Or.inr ⟨rfl, by simp [callPost, callFlags, retFlags, hnf, biV]⟩
    · exact Or.inl (by simp [callPost, callClean, hnf])

end Midfall.Proofs.Coverage
