import Midfall.Ir.Blocks.Lagrange
import Midfall.Proofs.Coverage.Sections.BatchInvert

/-!
# Midfall.Proofs.Coverage.Sections.LagrangeParts: the first half of the Lagrange block

## Purpose
The Lagrange block computes `x^n`, inverts a table of denominators in one call, and turns the
inverses into Lagrange values. This file proves these three groups of statements accepted, each
between two bounds; `Midfall.Proofs.Coverage.Sections.Lagrange` has the other three and the whole
section. Layer: coverage (SPEC §3, §11).

## Main definitions
* `LagAt L P t`: the numbers of the plan `P`, read in the layout `L`: the table starts at `data[t]`.
* `lagNames`: the names the block introduces.
* `tabN`, `tabK`, `tabS`: scope, known values and bound once the table is set up.

## Main statements
* `table_ok`: **a loop over the table is accepted if its body is**, for any table length.
* `xPow_ok`, `den_ok`, `values_ok`: the three groups.

## Proof strategy
One tactic per statement (`Sections.Steps`), after the plan's addresses are rewritten as addresses
of slots (`LagAt`). The known values are the cursor `mptr`, at entry `e` of the table at the head of
round `e`, and the end `mptr_end`. The table is written twice by the same loop with different
bodies, so the loop is proved once for any body. The number of entries depends on whether there are
public inputs, by one conditional statement: `den_ok` splits on it and joins at once.

## Assumptions
None beyond the hypotheses of `LagAt`, which `LagFacts.at` proves.

## References
`Midfall/Ir/Blocks/Lagrange.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap}

/-- **The numbers of the block, for a table that starts at `data[t]`**: the plan's addresses as
    slots of the layout's regions, and the sizes that keep every access inside its region. -/
structure LagAt (L : Layout) (P : LagrangePlan) (t : Nat) : Prop where
  /-- `X_N_MPTR` is the table's first word. -/
  xn : P.xN = L.addr .data t
  /-- Entry `e` is `data[t + e]`. -/
  tab : ∀ e, P.tab e = t + e
  /-- The named slots from `X_N_MPTR` on are the table's entries. -/
  slot : ∀ e, P.at' (26 + e) = L.addr .data (t + e)
  /-- `X_MPTR`, 21 words before the table. -/
  x : P.at' 5 = L.addr .data (t - 21) ∧ dataIx P.challengeMptr (P.at' 5) = t - 21
  /-- The payload's base; its first seven words are read. -/
  vk : P.vkMptr = L.addr .vk 0 ∧ 7 ≤ (L.region .vk).words
  /-- The scratch of `batch_invert`, with room for its products and frame. -/
  inv : P.batchInvMptr = L.addr .inv 0 ∧ P.den + 5 ≤ (L.region .inv).words
  /-- The table and what the last loops read after it are in `data`. -/
  words : t + 194 ≤ (L.region .data).words ∧ P.den ≤ 174
  /-- The number of squarings is a small number. -/
  k : P.k < 256
  /-- The calldata positions of the public inputs do not wrap. -/
  inst : P.instanceCptr + 32 * P.numInstances < 2 ^ 256

/-- The new names of the block, with the names of its loops. -/
def lagNames : List String :=
  ["k", "x", "x_n", "idx", "omega", "mptr", "mptr_end", "pow_of_omega", "x_n_minus_1",
   "l_i_common", "l_blind", "l_i_cptr", "l_i_cptr_end", "instance_eval", "instance_cptr",
   "instance_cptr_end", "x_n_minus_1_inv", "l_last", "l_0"]

/-- The scope of the block after its table is set up. -/
def tabN (ns : List String) : List String :=
  "mptr_end" :: "mptr" :: "omega" :: "x_n" :: "x" :: "k" :: ns

/-- What is known at the head of round `e` of a loop over the table. -/
def tabK (L : Layout) (P : LagrangePlan) (t e : Nat) : List (String × U256) :=
  [("mptr", BitVec.ofNat 256 (L.addr .data (t + e))),
   ("mptr_end", BitVec.ofNat 256 (L.addr .data (t + P.den))), ("r", BitVec.ofNat 256 frMod)]

/-- **A loop over the table is accepted**, for any number of entries, if its body is: `hb`, in every
    round `e` the body keeps the bound with the cursor at entry `e`; `her`, the body prints the same
    in every round. `N` is the scope around the loop and `cl`, `F` its flag side, which the loop
    keeps. The loop declares `pow_of_omega`, so this name must be free (`hN`). Used twice, before
    and after the inversion. -/
theorem table_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t : Nat}
    (hP : LagAt C.L P t) {N F : List String} {cl : Bool} (body : Nat → PCode)
    (hN : "pow_of_omega" ∉ N) (hF : ∀ y ∈ F, y ∈ N) (hmF : "mptr" ∉ F)
    (hmem : "mptr" ∈ N ∧ "mptr_end" ∈ N ∧ "omega" ∈ N ∧ "r" ∈ N)
    (her : ∀ e, (body e).toACode.emit = (body 0).toACode.emit)
    (hb : ∀ e < P.den, Acc1 C none
      { ns := "pow_of_omega" :: N, K := tabK C.L P t e, D := persD C.L false, clean := cl,
        flags := F } (body e).toACode
      { ns := "pow_of_omega" :: N, K := tabK C.L P t e, D := persD C.L false, clean := cl,
        flags := F }) :
    Acc1 C none { ns := N, K := tabK C.L P t 0, D := persD C.L false, clean := cl, flags := F }
      (overTablePC P body).toACode
      { ns := N, K := tabK C.L P t P.den, D := persD C.L false, clean := cl, flags := F } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have b1 := C.L.bounded .data
  obtain ⟨-, -, -, -, ⟨a5, a6⟩, -, ⟨a7, a8⟩, -, -⟩ := hP
  obtain ⟨m1, m2, m3, m4⟩ := hmem
  have hpF : "pow_of_omega" ∉ F := fun e => hN (hF _ e)
  simp only [overTablePC, PCode.toACode, toACodeL, PExpr.toAExpr, a5]
  refine Acc1.loopS
    (S := { ns := N, K := tabK C.L P t 0, D := persD C.L false, clean := cl, flags := F })
    ["pow_of_omega"]
    (tabK C.L P t) (fun _ => persD C.L false)
    (fun e =>
        { ns := "pow_of_omega" :: N, K := tabK C.L P t e, D := persD C.L false, clean := cl,
          flags := F })
    (fun e => ?_) ?_ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_) (fun j hj => ?_) ?_ hF
  · simp only [emitL, her e, stmtsBeq_refl, Bool.and_self]
  · unfold tabK
    sletU
    exact Acc.nil (SLe.refl _ _)
  · unfold tabK
    aok
  · unfold tabK
    refine stat_lt_iff (x := C.L.addr .data (t + j)) (y := C.L.addr .data (t + P.den))
      ?_ ?_ ?_ ?_ ?_
    · ev
    · ev
    all_goals simp only [Layout.addr]; omega
  · apply Acc1.blockS []
    · refine Acc.cons (hb j hj) ?_
      unfold tabK
      ssetU
      exact Acc.nil (SLe.refl _ _)
    · unfold tabK
      kle [m1, m2, m4]
    · exact fun y hy => ⟨hy, by simp [hF y hy]⟩
  · unfold tabK
    apply Acc1.blockS []
    · sset (C.L.addr .data (t + (j + 1)))
      exact Acc.nil (SLe.refl _ _)
    · kle [m1, m2, m4]
    · exact fun y hy => ⟨hy, by simp [hF y hy]⟩
  · unfold tabK
    kle [m1, m2, m4]

/-- **The powers of `x`** are accepted: `x` is read and `x^n` computed by `k` squarings. Of the
    known values only `r` is kept. -/
theorem xPow_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t : Nat}
    (hP : LagAt C.L P t) (ht : 21 ≤ t) {ns : List String} (hn : ∀ x ∈ lagNames, x ∉ ns)
    (hr : "r" ∈ ns) :
    Acc C none (cutS C.L ns false true) (toACodeL (xPowPC P))
      { ns := "x_n" :: "x" :: "k" :: ns, K := [("r", BitVec.ofNat 256 frMod)], D := persD C.L false,
        clean := true, flags := [] } := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  obtain ⟨-, -, -, ⟨a3, a4⟩, -, -, ⟨a7, a8⟩, a9, -⟩ := hP
  simp only [lagNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hn
  rw [a3] at a4
  simp only [xPowPC, PCode.toACode, toACodeL, PExpr.toAExpr, a3, a4]
  unfold cutS
  slet P.k
  sletU
  sletU
  refine Acc.cons (Acc1.loopS ["idx"] (fun j => [("idx", BitVec.ofNat 256 j),
    ("k", BitVec.ofNat 256 P.k), ("r", BitVec.ofNat 256 frMod)]) (fun _ => persD C.L false)
    (fun j =>
        { ns := "idx" :: "x_n" :: "x" :: "k" :: ns,
          K := [("idx", BitVec.ofNat 256 j), ("k", BitVec.ofNat 256 P.k),
            ("r", BitVec.ofNat 256 frMod)],
          D := persD C.L false, clean := true, flags := [] })
    (K' := [("r", BitVec.ofNat 256 frMod)])
    (fun j => ?_) ?_ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ?_) (fun j hj => ?_) ?_ (by simp))
    (Acc.nil (SLe.refl _ _))
  · simp [stmtsBeq_refl]
  · slet 0
    exact Acc.nil (SLe.refl _ _)
  · aok
  · refine stat_lt_iff (x := j) (y := P.k) ?_ ?_ (by omega) (by omega) Iff.rfl
    · ev
    · ev
  · apply Acc1.blockS []
    · ssetU
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]
    · simp
  · apply Acc1.blockS []
    · sset (j + 1)
      exact Acc.nil (SLe.refl _ _)
    · kle [hr]
    · simp
  · kle [hr]

/-- The bound between two groups of statements after the table is set up: the names `N`, the two
    cursors at the entries `e` and `N`, and the flag side `cl`. -/
def tabS (L : Layout) (P : LagrangePlan) (t : Nat) (N : List String) (e : Nat) (cl : Bool) :
    SState :=
      { ns := N, K := tabK L P t e, D := persD L false, clean := cl,
        flags := if cl then [] else ["success"] }

/-- **The denominators and their inversion** are accepted, with or without public inputs: the table
    is written, `x^n - 1` stored after it, and `batch_invert` called. Afterwards the bound is not
    clean and `success` is the flag. Hypothesis `hb`: the helper is in the table. -/
theorem den_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t : Nat}
    (hP : LagAt C.L P t) {ns : List String} (hn : ∀ x ∈ lagNames, x ∉ ns)
    (hr : "r" ∈ ns) (hs : "success" ∈ ns) (s : Nat) {b : BatchAt}
    (hb : C.F.lookup "batch_invert" = some (batchInvertPF b).sig.2) :
    Acc C none
      { ns := "x_n" :: "x" :: "k" :: ns, K := [("r", BitVec.ofNat 256 frMod)], D := persD C.L false,
        clean := true, flags := [] }
      (toACodeL (denominatorsPC P s)) (tabS C.L P t ("x_n_minus_1" :: tabN ns) P.den false) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have hP' := hP
  obtain ⟨a1, a2, -, -, ⟨a5, a6⟩, ⟨a10, a11⟩, ⟨a7, a8⟩, -, -⟩ := hP
  simp only [lagNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hn
  have hden : 1 ≤ P.den := by unfold LagrangePlan.den; split <;> omega
  have hbat : P.batchAt s = ⟨P.den - 1 + 2, .data, t, .inv, 0, s⟩ := by
    simp only [LagrangePlan.batchAt, a2, Nat.add_zero, BatchAt.mk.injEq, and_true]; omega
  have htail : Acc C none
    { ns := tabN ns, K := tabK C.L P t 0, D := persD C.L false, clean := true, flags := [] }
      [(overTablePC P fun e => .store (pv "mptr") .data (P.tab e)
        (.op3 .addmod (pv "x") (.op2 .sub (pv "r") (pv "pow_of_omega")) (pv "r"))).toACode,
       .letE "x_n_minus_1" (.op3 .addmod (.var "x_n") (.op2 .sub (.var "r") (.lit 1)) (.var "r")),
       .store (.var "mptr_end") .data (P.tab P.den) (.var "x_n_minus_1"),
       .call false ["success"] "batch_invert" [.var "success", .lit (C.L.addr .data t),
         .op2 .add (.var "mptr_end") (.lit 0x20), .lit P.batchInvMptr, .var "r"]
         (batchInvertI (P.batchAt s))]
      (tabS C.L P t ("x_n_minus_1" :: tabN ns) P.den false) := by
    refine Acc.cons (table_ok h hm hP' _ (by simp [tabN, hn]) (by simp) (by simp)
      (by simp [tabN, hr]) (fun _ => rfl) fun e he => ?_) ?_
    · simp only [PCode.toACode, PExpr.toAExpr, a2]
      unfold tabN tabK
      refine Acc1.storeS ?_ ?_ ?_ (by omega) (h.isRom (by decide))
        (persD_write_data h hm (by omega))
      · aok
      · aok
      · ev
    · rw [hbat, a2, a10]
      unfold tabN tabK
      sletU
      sstore (persD_write_data h hm (by omega))
      refine Acc.cons (batch_call h hm (P.den - 1) t s hb (by omega) (by omega) (by simp [hs])
        (by simp [look_cons]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (Acc.nil ?_)
      · aok
      · aok
      · aok
      · aok
      · aok
      · ev
      · ev
      · ev
      · ev
      · exact SLe.refl _ _
  simp only [denominatorsPC, toACodeL_append, toACodeL, PCode.toACode, PExpr.toAExpr,
    LagrangePlan.xNE, a5, a1]
  sletU
  slet (C.L.addr .data t)
  by_cases h0 : P.numInstances = 0
  · have hd : P.den = P.numNegLagranges + 1 := by simp [LagrangePlan.den, h0]
    rw [ite_eq_left h0]
    simp only [toACodeL, PCode.toACode, PExpr.toAExpr]
    slet (C.L.addr .data (t + P.numNegLagranges))
    sset (C.L.addr .data (t + P.den))
    exact htail.strengthen ⟨rfl, by unfold tabK; kle [], DLe.refl _ _, Or.inl rfl⟩
  · have hd : P.den = P.numInstances + P.numNegLagranges := by simp [LagrangePlan.den, h0]
    rw [ite_eq_right h0]
    simp only [toACodeL]
    slet (C.L.addr .data (t + P.den))
    exact htail.strengthen ⟨rfl, by unfold tabK; kle [], DLe.refl _ _, Or.inl rfl⟩

/-- **From inverses to Lagrange values**: the second loop over the table is accepted. -/
theorem values_ok (h : IsMain C.L m) (hm : m.ok = true) {P : LagrangePlan} {t : Nat}
    (hP : LagAt C.L P t) {ns : List String} (hn : ∀ x ∈ lagNames, x ∉ ns)
    (hr : "r" ∈ ns) (hs : "success" ∈ ns) :
    Acc C none (tabS C.L P t ("x_n_minus_1" :: tabN ns) P.den false)
      (toACodeL (lagrangeValuesPC P))
      (tabS C.L P t ("l_i_common" :: "x_n_minus_1" :: tabN ns) P.den false) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := invZone h hm
  have hP' := hP
  obtain ⟨a1, a2, -, -, ⟨a5, a6⟩, -, ⟨a7, a8⟩, -, -⟩ := hP
  simp only [lagNames, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at hn
  simp only [lagrangeValuesPC, toACodeL, PCode.toACode, PExpr.toAExpr, LagrangePlan.xNE, a5, a1]
  unfold tabS tabN tabK
  sset (C.L.addr .data t)
  sletU
  refine Acc.cons ((table_ok h hm hP' _ (by simp [hn]) (by simp [hs]) (by simp) (by simp [hr])
    (fun _ => rfl) fun e he => ?_).strengthen ⟨rfl, by unfold tabK; kle [], DLe.refl _ _,
    FLe.refl _⟩) (Acc.nil (SLe.refl _ _))
  simp only [PCode.toACode, PExpr.toAExpr, a2]
  unfold tabK
  refine Acc1.storeS ?_ ?_ ?_ (by omega) (h.isRom (by decide)) (persD_write_data h hm (by omega))
  · aok
  · aok
  · ev

/-- The bound after the sum `l_blind`: the cursor `l_i_cptr` is at entry `e`. -/
def curS (L : Layout) (P : LagrangePlan) (t : Nat) (N : List String) (e : Nat) : SState :=
  { ns := N,
    K := [("l_i_cptr", BitVec.ofNat 256 (L.addr .data (t + e))),
      ("mptr_end", BitVec.ofNat 256 (L.addr .data (t + P.den))), ("r", BitVec.ofNat 256 frMod)],
    D := persD L false, clean := false, flags := ["success"] }

/-- The scope after the sum `l_blind`. -/
def curN (ns : List String) : List String :=
  "l_i_cptr" :: "l_blind" :: "l_i_common" :: "x_n_minus_1" :: tabN ns

end Midfall.Proofs.Coverage
