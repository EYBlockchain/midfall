import Midfall.Gen.Plan.Direct.Section
import Midfall.Proofs.Coverage.Sections.Direct.Reads

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Start: loops, the sums and the powers of `y`

## Purpose
Before the identities the section of the direct quotient sets all sums to 0 and computes the powers
of `y`, each in a loop. This file has the rule for such loops and proves that the check accepts
these two. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `loop_ok`: a loop over `n` words, for a property of the slots.
* `zero_ok`: the sums.
* `powers_ok`: the powers of `y`.

## Proof strategy
In a loop the check knows the loop's variable in each round, so it knows the address of each word.
A property `P k` says what is written after `k` rounds; `AccM` gives a next set of slots for each
round, and `rounds` makes a sequence of them for the loop rule `Acc1.loopS`.

## Assumptions
None beyond `Fits`.

## Not covered
The copies between the two: `Sections/Direct/Copies.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean`; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm
open Midfall.Proofs.Quotient.Direct

variable {C : Ctx} {fs : Option (List String)} {ns : List String}

/-! ### Loops -/

/-- A sequence of slots for `n` rounds: if each round has a next element, there is a sequence. -/
theorem rounds {R : Nat → DSet → DSet → Prop} {P : Nat → DSet → Prop} {S : DSet} (h0 : P 0 S) :
    ∀ {n : Nat}, (∀ k < n, ∀ T, P k T → ∃ T', R k T T' ∧ P (k + 1) T') →
      ∃ f : Nat → DSet, f 0 = S ∧ (∀ k ≤ n, P k (f k)) ∧ ∀ k < n, R k (f k) (f (k + 1))
  | 0, _ => ⟨fun _ => S, rfl, fun k hk => by obtain rfl := Nat.le_zero.mp hk; exact h0,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, h => by
      obtain ⟨f, f0, f1, f2⟩ := rounds h0 (n := n) fun k hk => h k (by omega)
      obtain ⟨T', r1, r2⟩ := h n (by omega) (f n) (f1 n (Nat.le_refl n))
      refine ⟨fun k => if k ≤ n then f k else T', by simp [f0], fun k hk => ?_, fun k hk => ?_⟩
      · by_cases e : k ≤ n
        · simpa [e] using f1 k e
        · obtain rfl : k = n + 1 := by omega
          simpa using r2
      · by_cases e : k + 1 ≤ n
        · simpa [e, show k ≤ n by omega] using f2 k (by omega)
        · obtain rfl : k = n := by omega
          simpa using r1

/-- **A loop over `n` words from the address `a` on**, for a property `P k` of the slots after `k`
    rounds. Hypotheses: `x` is a new name; `b = a + 32·n` is the end, a word; every round prints the
    same; round `k` is accepted when `x` is known to be `a + 32·k`. -/
theorem loop_ok {n a b : Nat} {x : String} {body : Nat → List ACode} {P : Nat → DSet → Prop}
    (hx : x ∉ ns) (hv : C.L.varFree x = true) (hb : b = a + 32 * n) (hw : b < 2 ^ 256)
    (he : ∀ k, emitL (body k) = emitL (body 0))
    (h : ∀ k < n, AccM C fs (x :: ns) [(x, BitVec.ofNat 256 (a + 32 * k))] (body k) (x :: ns)
      [(x, BitVec.ofNat 256 (a + 32 * k))] (P k) (P (k + 1))) :
    AccM C fs ns [] [.forN n [.letE x (.lit a)] (.op2 .lt (.var x) (.lit b))
      (fun _ => [.assign x (.op2 .add (.var x) (.lit 0x20))]) body] ns [] (P 0) (P n) := by
  -- Strategy: `rounds` gives the slots `f k` before round `k`; then `Acc1.loopS`, where only `x` is
  -- known: it is `a + 32·k` before round `k`.
  refine AccM.one fun S hS => ?_
  obtain ⟨f, f0, f1, f2⟩ := rounds hS h
  subst f0
  refine ⟨f n, ?_, f1 n (Nat.le_refl n)⟩
  have hk : ∀ v : U256, look [(x, v)] x = some v := fun v => by simp [look_cons]
  refine Acc1.loopS [x] (fun k => [(x, BitVec.ofNat 256 (a + 32 * k))]) f
    (fun k => lb (x :: ns) [(x, BitVec.ofNat 256 (a + 32 * k))] (f (k + 1)))
    (fun k => by rw [he k]; simp [stmtsBeq_refl]) ?_ (fun k hk' => ⟨?_, ?_⟩) (fun k hk' => ?_)
    (fun k hk' => ?_) (fun _ _ h => by cases h) (fun _ h => by cases h)
  · exact Acc.cons (Acc1.letE_low rfl hx hv (kle_front rfl)) (Acc.nil (SLe.refl _ _))
  · exact ok_op2 (ok_var (by simp)) rfl
  · exact stat_lt_iff (hk _) rfl (by omega) (by omega) (by omega)
  · exact Coverage.Qvm.Acc1.block_to [] (f2 k hk') rfl rfl rfl rfl (by simp [look_cons])
      (DLe.refl _ _)
  · refine Coverage.Qvm.Acc1.block_to [] (Acc.cons (Acc1.assign_low (T := lb (x :: ns)
      [(x, BitVec.ofNat 256 (a + 32 * k))] (f (k + 1))) (x := x)
      (K' := [(x, BitVec.ofNat 256 (a + 32 * (k + 1)))]) (ok_op2 (ok_var (by simp)) rfl) (by simp)
      hv fun y v hy => ?_) (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl (by simp [look_cons])
      (DLe.refl _ _)
    rw [look_kset]
    by_cases e : x = y
    · subst e
      rw [hk] at hy
      rw [ite_eq_left rfl, ← hy]
      simp only [AExpr.stat, hk, Op2.eval, ← BitVec.ofNat_add]
      congr 2
    · simp [look, e] at hy

variable {p : ℕ} {D : Placed p}

/-! ### The sums -/

/-- **All sums start at 0.** -/
theorem zero_ok (h : Fits C.L D) (hx : "q_o" ∉ ns) :
    AccM C fs ns [] [(zeroPC D).toACode] ns [] (Mem C.L D 0 0 [])
      (Mem C.L D (D.A.nsel + 1) 0 []) := by
  -- Strategy: without a bucket one store; else round `k` of the loop is a store into bucket `k`,
  -- and the last one into the main sum, which is the next word.
  have o := h.order
  have hn := h.nsel
  have ad := h.addrs
  unfold zeroPC
  dsimp only
  split
  · next h0 =>
      exact AccM.one fun S hS => ⟨_, Acc1.storeS rfl rfl (by rw [ad.2.2.2.1]; rfl)
        (by rw [o.2.2.2.1]; exact Nat.one_pos) (h.isRom (by decide)) (DLe.refl _ _),
        hS.write_numer h (by omega)⟩
  · next h0 =>
      have key := loop_ok (C := C) (fs := fs) (ns := ns) (n := D.P.cols.length + 1) (a := 0)
        (b := 32 * (D.P.cols.length + 1)) (x := "q_o")
        (body := fun i => toACodeL [.store (padd (pn "Q_BUCKET_0" D.A.sel) (pv "q_o"))
          (if i < D.P.cols.length then "sel" else "numer")
          (if i < D.P.cols.length then i else 0) (pd 0)])
        (P := fun k => Mem C.L D k 0 []) hx (h.free (by decide)) (by omega) (by omega)
        (fun _ => rfl) fun k hk => ?_
      · rw [hn]; exact key
      · refine AccM.one fun S hS => ?_
        have hs : ∀ i, 0 + 32 * k = 32 * i → (AExpr.op2 .add (.lit D.A.sel) (.var "q_o")).stat
            [("q_o", BitVec.ofNat 256 (0 + 32 * k))] =
              some (BitVec.ofNat 256 (D.A.sel + 32 * i)) := fun i e => by
          simp [AExpr.stat, look_cons, Op2.eval, BitVec.ofNat_add, ← e]
        by_cases hlt : k < D.P.cols.length
        · simp only [hlt, ite_true]
          exact ⟨_, Acc1.storeS (ok_op2 rfl (ok_var (by simp))) rfl
            (by rw [ad.2.2.1]; exact hs k (by omega)) (by rw [o.2.2.1]; omega)
            (h.isRom (by decide)) (DLe.refl _ _),
            hS.write_sel h (by omega) (Nat.le_refl _) (.inr rfl)⟩
        · obtain rfl : k = D.P.cols.length := by omega
          simp only [Nat.lt_irrefl, ite_false]
          refine ⟨_, Acc1.storeS (ok_op2 rfl (ok_var (by simp))) rfl
            (by rw [ad.2.2.2.1, h.numer, hn]; exact hs _ (by omega))
            (by rw [o.2.2.2.1]; exact Nat.one_pos) (h.isRom (by decide)) (DLe.refl _ _), ?_⟩
          have := hS.write_numer h (by omega)
          rwa [hn] at this

/-! ### The powers of `y` -/

/-- **The powers of `y`.** -/
theorem powers_ok (h : Fits C.L D) {z : Nat} {As : List (Area (Fr p))} (hy : "y" ∈ ns)
    (hr : "q_r" ∈ ns) (h1 : "q_y_pow" ∉ ns) (h2 : "q_p" ∉ ns) :
    AccM C fs ns [] [(powersPC D).toACode] ns [] (Mem C.L D z 0 As) (Mem C.L D z D.P.m As) := by
  -- Strategy: a block with one variable whose value the check does not know; in it a loop whose
  -- round `k` stores that variable in word `k` and multiplies it by `y`.
  have o := h.order
  refine AccM.one fun S hS => ?_
  obtain ⟨S', l1, l2⟩ := loop_ok (C := C) (fs := fs) (ns := "q_y_pow" :: ns) (n := D.P.m)
    (a := D.A.spow) (b := D.A.spow + 32 * D.P.m) (x := "q_p")
    (body := fun k => toACodeL [.store (pv "q_p") "spow" k (pv "q_y_pow"),
      .assign "q_y_pow" (pmulmod (pv "q_y_pow") (pv "y") (pv "q_r"))])
    (P := fun k => Mem C.L D z k As) (by simp [h2]) (h.free (by decide)) rfl (by omega)
    (fun _ => rfl) (fun k hk => by
      refine AccM.cons (Q := Mem C.L D z (k + 1) As) (fun T hT => ⟨_, Acc1.storeS
        (ok_var (by simp)) (ok_var (by simp)) (by
          rw [h.addrs.2.2.2.2.1]; simp [PExpr.toAExpr, AExpr.stat, look_cons])
        (by rw [o.2.2.2.2.1]; exact hk) (h.isRom (by decide)) (DLe.refl _ _),
        hT.write_spow h hk⟩) (AccM.one fun T hT => ⟨T, ?_, hT⟩)
      exact Acc1.assign_low (ok_op3 (ok_var (by simp)) (ok_var (by simp [hy]))
        (ok_var (by simp [hr]))) (by simp) (h.free (by decide))
        (KLe.kset_fresh _ (by simp [look]))) S hS
  exact ⟨S', Coverage.Qvm.Acc1.block_to ["q_y_pow"] (Acc.cons (T1 := lb ("q_y_pow" :: ns) [] S)
    (Acc1.letE_low rfl h1 (h.free (by decide)) fun _ _ h => by cases h) l1) rfl rfl rfl rfl
    (by simp) (DLe.refl _ _), l2⟩

end Midfall.Proofs.Coverage.Direct
