import Midfall.Proofs.Coverage.Sections.Quotient.Perm.Runs

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Perm.Sets: the identities of the permutation body

## Purpose
The check accepts the four identities of the permutation argument, once the tables are filled: the
two boundary identities, the loop of the continuity identity, and the loop over the sets with the
loop over a set's columns inside. Layer: coverage (SPEC §3).

## Main definitions
* `headVals`: the constants the body declares first, by name.
* `bodyNames`: the names it declares after them.
* `Head`: a scope with these constants in which the other names are new.

## Main statements
* `boundary_ok`: identities 1 and 2.
* `cont_ok`: identity 3.
* `col_ok`: one column of a set.
* `set_ok`: one set of identity 4.
* `sets_ok`: identity 4.

## Proof strategy
Every load is of a word of the filled tables, at the sum of a table's address, which is a constant
of the head, and of an offset made from the loops' counters, which are known in each iteration. The
values of the evaluations are not known, so an assignment to one keeps the state.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust `quotient.rs` 1358-1534.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm.Perm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-- **The constants of the body** (`permHeadPC`), by name. -/
def headVals (P : NativePlan) (p : PermPlan) : List (String × Nat) :=
  [("delta", p.delta), ("q_perm_vals", P.stack + 32 * 0), ("q_perm_sigmas", P.stack + 32 * p.n),
   ("q_perm_z_cur", P.stack + 32 * p.kCur), ("q_perm_z_next", P.stack + 32 * p.kNext),
   ("q_perm_z_last", P.stack + 32 * p.kLast), ("q_perm_delta_base_ptr", P.stack + 32 * p.kDelta),
   ("q_perm_num_cols", p.n), ("q_perm_num_sets", p.m), ("q_perm_chunk_len", p.chunk),
   ("q_perm_delta_chunk", p.deltaChunk)]

/-- **The names the body declares after its constants**, but for those of the copy loops. -/
def bodyNames : List String :=
  ["q_perm_eval", "q_perm_zn", "q_perm_i", "q_perm_cur", "q_perm_prev", "q_perm_set",
   "q_perm_start", "q_perm_end", "q_perm_left", "q_perm_right", "q_perm_delta_pow", "q_perm_j",
   "q_perm_off", "q_perm_v", "q_perm_s"]

/-- **A scope with the constants of the body**, in which the names of the rest are new. -/
structure Head (P : NativePlan) (p : PermPlan) (ns : List String) (K : List (String × U256)) :
    Prop extends Around P.fold ns K where
  /-- The constants. -/
  vals : ∀ t ∈ headVals P p, (t.1, BitVec.ofNat 256 t.2) ∈ K
  /-- The other names. -/
  fresh : ∀ x ∈ bodyNames, x ∉ ns

section
variable {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)}
  {ns : List String} {K : List (String × U256)} {d : Nat} {P : NativePlan} {p : PermPlan}

/-- The tables' addresses and the sizes are known. -/
theorem Head.known (H : Head P p ns K) :
    (("delta", BitVec.ofNat 256 p.delta) ∈ K ∧
      ("q_perm_vals", BitVec.ofNat 256 (P.stack + 32 * 0)) ∈ K ∧
      ("q_perm_sigmas", BitVec.ofNat 256 (P.stack + 32 * p.n)) ∈ K ∧
      ("q_perm_z_cur", BitVec.ofNat 256 (P.stack + 32 * p.kCur)) ∈ K) ∧
    (("q_perm_z_next", BitVec.ofNat 256 (P.stack + 32 * p.kNext)) ∈ K ∧
      ("q_perm_z_last", BitVec.ofNat 256 (P.stack + 32 * p.kLast)) ∈ K ∧
      ("q_perm_delta_base_ptr", BitVec.ofNat 256 (P.stack + 32 * p.kDelta)) ∈ K) ∧
    ("q_perm_num_cols", BitVec.ofNat 256 p.n) ∈ K ∧
    ("q_perm_num_sets", BitVec.ofNat 256 p.m) ∈ K ∧
    ("q_perm_chunk_len", BitVec.ofNat 256 p.chunk) ∈ K ∧
    ("q_perm_delta_chunk", BitVec.ofNat 256 p.deltaChunk) ∈ K := by
  have := H.vals
  simp only [headVals, List.forall_mem_cons] at this
  tauto

/-- **A name of the body is new** in the scope with some of the others, `xs`, declared. -/
theorem Head.new (H : Head P p ns K) {x : String} (xs : List String)
    (h : x ∈ bodyNames ∧ x ∉ xs) : x ∉ xs ++ ns := fun hc =>
  (List.mem_append.mp hc).elim h.2 (H.fresh x h.1)

/-- **A word of a table**: the load at `t + 32 e`, for a table's address `t` in the head and an
    index expression `e` known to be `i`, is of scratch word `k + i`. -/
theorem tab_ok (E : Env L P.toMainMap R X P.fold) (hS : Around P.fold ns K)
    {t : String} {k i : Nat} {e : PExpr} (ht : (t, BitVec.ofNat 256 (P.stack + 32 * k)) ∈ K)
    (he : e.toAExpr.ok L (GS L R X ns K d) = true) (hi : Holds K e.toAExpr i)
    (hd : k + i < d) (hs : d ≤ R.nst) :
    (PExpr.load (tabAt t e) "stack" (k + i)).toAExpr.ok L (GS L R X ns K d) = true := by
  refine stack_at E (ok_op2 (ok_var (hS.keys _ ht).1) (ok_op2 rfl he)) ?_ hd hs
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact stat_add' (holds_var hS ht) (stat_shl5 hi)

/-- **Identities 1 and 2 are accepted**: the names `q_perm_eval` and `q_perm_zn` stay in scope. -/
theorem boundary_ok (E : Env L P.toMainMap R X P.fold) (H : Head P p ns K) (hN : NamedWf R P)
    (h1 : 0 < p.m) (hn : Folding.Has P.fold (p.first + 1 + 2 * p.m)) (hd : p.kDelta ≤ d)
    (hs : d ≤ R.nst) :
    Acc (qC L F) fs (GS L R X ns K d) (toACodeL (permBoundaryPC P p))
      (GS L R X ("q_perm_zn" :: "q_perm_eval" :: ns) K d) := by
  -- Strategy: line by line; the two loads are of the first and of the last word of the table
  -- `z_cur`.
  have f1 := H.fresh "q_perm_eval" (by decide)
  have f2 := H.fresh "q_perm_zn" (by decide)
  have hk : p.kCur + (p.m - 1) < d := by
    simp only [PermPlan.kDelta, PermPlan.kLast, PermPlan.kNext] at hd; omega
  have S1 := H.toAround.cons "q_perm_eval"
  have f2' : "q_perm_zn" ∉ "q_perm_eval" :: ns := by simp [f2]
  have S2 := S1.cons "q_perm_zn"
  have n1 := H.look_none f1
  have v1 : L.varFree "q_perm_eval" = true := E.free (by decide)
  obtain ⟨⟨-, -, -, hz⟩, -⟩ := H.known
  have hzn : "q_perm_z_cur" ∈ ns := (H.keys _ hz).1
  have r1 := ok_var (L := L) (S := GS L R X _ K d) S1.hr
  have r2 := ok_var (L := L) (S := GS L R X _ K d) S2.hr
  have z2 := ok_var (L := L) (S := GS L R X ("q_perm_zn" :: "q_perm_eval" :: ns) K d)
    (x := "q_perm_zn") List.mem_cons_self
  rw [permBoundaryPC, toACodeL_append, toACodeL_append, toACodeL_append]
  refine Acc.append (Acc.append (Acc.append
    (Acc.cons (Acc1.letE_new H.toAround rfl f1 (E.free (by decide)))
      (Acc.cons (Acc1.assign_keep ?_ List.mem_cons_self n1 v1) (Acc.nil (SLe.refl _ _))))
    (familyFold_ok E S1 (s := ⟨p.first, none⟩) (hn.site (by omega)) (fun _ h => by cases h)
      List.mem_cons_self hs))
    (Acc.cons (Acc1.letE_new S1 ?_ f2' (E.free (by decide)))
      (Acc.cons (Acc1.assign_keep ?_ (List.mem_cons_of_mem _ List.mem_cons_self) n1 v1)
        (Acc.nil (SLe.refl _ _)))))
    (familyFold_ok E S2 (s := ⟨p.first + 1, none⟩) (hn.site (by omega)) (fun _ h => by cases h)
      (List.mem_cons_of_mem _ List.mem_cons_self) hs)
  · exact ok_op3 (data_ok E hN.l0 hs) (ok_op3 rfl (ok_op2 r1 (stack_at E
      (ok_var (List.mem_cons_of_mem _ hzn)) (holds_var S1 hz) (by omega) hs)) r1) r1
  · refine stack_at E (ok_op2 (ok_var (List.mem_cons_of_mem _ hzn)) rfl) ?_ hk hs
    rw [Nat.mul_add, ← Nat.add_assoc]
    exact stat_add' (holds_var S1 hz) (stat_lit _)
  · exact ok_op3 (data_ok E hN.lLast hs) (ok_op3 (ok_op3 z2 z2 r2) (ok_op2 r2 z2) r2) r2

/-- **Identity 3 is accepted**, and keeps the state. -/
theorem cont_ok (E : Env L P.toMainMap R X P.fold) (H : Head P p ns K) (hN : NamedWf R P)
    (hn : Folding.Has P.fold (p.first + 1 + 2 * p.m)) (hd : p.kDelta ≤ d) (hs : d ≤ R.nst) :
    Acc (qC L F) fs (GS L R X ("q_perm_zn" :: "q_perm_eval" :: ns) K d)
      (toACodeL (permContPC P p))
      (GS L R X ("q_perm_zn" :: "q_perm_eval" :: ns) K d) := by
  -- Strategy: a loop from 1 to `m`; in iteration `t` the counter is `t + 1`, and the two loads are
  -- of word `t + 1` of the table `z_cur` and of word `t` of the table `z_last`.
  rw [permContPC]
  split
  · exact Acc.nil (SLe.refl _ _)
  next h1 =>
  simp only [PermPlan.kDelta, PermPlan.kLast, PermPlan.kNext] at hd
  have hsm := stack_small E hs
  have hf : ∀ x ∈ bodyNames, x ∉ ns := H.fresh
  have fi := hf "q_perm_i" (by decide)
  have fc := hf "q_perm_cur" (by decide)
  have fp := hf "q_perm_prev" (by decide)
  have S2 := (H.toAround.cons "q_perm_eval").cons "q_perm_zn"
  have gi : "q_perm_i" ∉ "q_perm_zn" :: "q_perm_eval" :: ns := by simp [fi]
  obtain ⟨⟨-, -, -, hz⟩, ⟨-, hl, -⟩, -⟩ := H.known
  refine Acc.cons (upLoop_ok (a := 1) E S2 (fun _ => d) gi (by decide) rfl rfl (fun _ _ => rfl)
    (fun _ _ => congrArg (some ∘ BitVec.ofNat 256) (by omega)) (by omega)
    (fun t => ?_) fun t ht => ?_) (Acc.nil (SLe.refl _ _))
  · refine erase_same ?_
    rw [toACodeL_append, toACodeL_append, Midfall.Proofs.Lowering.emitL_append,
      Midfall.Proofs.Lowering.emitL_append]
    exact congrArg₂ _ rfl (fold_erase _ _ _ _ _ _ _)
  have S3 := S2.known gi (BitVec.ofNat 256 (1 + t))
  have gc : "q_perm_cur" ∉ "q_perm_i" :: "q_perm_zn" :: "q_perm_eval" :: ns := by simp [fc]
  have S4 := S3.cons "q_perm_cur"
  have gp : "q_perm_prev" ∉ "q_perm_cur" :: "q_perm_i" :: "q_perm_zn" :: "q_perm_eval" :: ns := by
    simp [fp]
  have S5 := S4.cons "q_perm_prev"
  have hi := List.mem_cons_self (a := ("q_perm_i", BitVec.ofNat 256 (1 + t))) (l := K)
  have hr := ok_var (L := L)
    (S := GS L R X _ (("q_perm_i", BitVec.ofNat 256 (1 + t)) :: K) d) S5.hr
  have he : look (("q_perm_i", BitVec.ofNat 256 (1 + t)) :: K) "q_perm_eval" = none := by
    rw [look_cons, ite_eq_right (by decide)]; exact H.look_none (hf _ (by decide))
  refine block_up E S3 (xs := ["q_perm_prev", "q_perm_cur"]) (Nat.le_refl _) hs
    (fun q hq => (S3.keys q hq).2) ?_
  rw [toACodeL_append]
  refine Acc.append (Acc.cons (Acc1.letE_new S3 ?_ gc (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S4 ?_ gp (E.free (by decide)))
    (Acc.cons (Acc1.assign_keep ?_ (by simp) he (E.free (by decide))) (Acc.nil (SLe.refl _ _)))))
    (familyFold_ok E S5 (s := ⟨p.first + 1, some ("q_perm_i", t + 1)⟩) (hn.loop (by omega))
      (fun i h => ?_) (by simp) hs)
  · rw [Nat.add_comm t 1]
    exact tab_ok E S3 (List.mem_cons_of_mem _ hz) (ok_var (by simp)) (holds_var S3 hi)
      (by omega) hs
  · have := stat_sub (holds_var S4 hi) (stat_lit 1) (Nat.le_add_right 1 t)
    rw [Nat.add_sub_cancel_left] at this
    exact tab_ok E S4 (List.mem_cons_of_mem _ hl) (ok_op2 (ok_var (by simp)) rfl) this
      (by simp only [PermPlan.kLast, PermPlan.kNext]; omega) hs
  · exact ok_op3 (data_ok E hN.l0 hs)
      (ok_op3 (ok_var (by simp)) (ok_op2 hr (ok_var (by simp))) hr) hr
  · cases h
    exact ⟨by simp, by rw [Nat.add_comm t 1]; exact holds_var S5 hi⟩

/-- **One column of a set is accepted**, in a scope where the loop's counter is known to be `j` and
    the two products and the power of `δ` are declared. -/
theorem col_ok (E : Env L P.toMainMap R X P.fold)
    (hS : Around P.fold ns K) (hN : NamedWf R P) {j : Nat}
    (hj : ("q_perm_j", BitVec.ofNat 256 j) ∈ K)
    (hv : ("q_perm_vals", BitVec.ofNat 256 (P.stack + 32 * 0)) ∈ K)
    (hg : ("q_perm_sigmas", BitVec.ofNat 256 (P.stack + 32 * p.n)) ∈ K) (hδ : "delta" ∈ ns)
    (hfr : ∀ x ∈ ["q_perm_off", "q_perm_v", "q_perm_s"], x ∉ ns)
    (hl : ∀ x ∈ ["q_perm_left", "q_perm_right", "q_perm_delta_pow"], x ∈ ns ∧ look K x = none)
    (hjn : j < p.n) (hd : 2 * p.n ≤ d) (hs : d ≤ R.nst) :
    Acc1 (qC L F) fs (GS L R X ns K d) (.block (toACodeL (permColPC P p j)))
      (GS L R X ns K d) := by
  -- Strategy: the offset is known, the two values are read from their tables; the three
  -- assignments are to names without a known value.
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    at hfr hl
  obtain ⟨f1, f2, f3⟩ := hfr
  obtain ⟨⟨l1, k1⟩, ⟨l2, k2⟩, l3, k3⟩ := hl
  have S1 := hS.known f1 (BitVec.ofNat 256 (32 * j))
  have g2 : "q_perm_v" ∉ "q_perm_off" :: ns := by simp [f2]
  have S2 := S1.cons "q_perm_v"
  have g3 : "q_perm_s" ∉ "q_perm_v" :: "q_perm_off" :: ns := by simp [f3]
  have S3 := S2.cons "q_perm_s"
  set S : SState := GS L R X ("q_perm_s" :: "q_perm_v" :: "q_perm_off" :: ns)
    (("q_perm_off", BitVec.ofNat 256 (32 * j)) :: K) d with hSd
  have hr : (AExpr.var "r").ok L S = true := ok_var S3.hr
  have oo : ∀ x ∈ ns, (AExpr.var x).ok L S = true := fun x hx => ok_var (by simp [hSd, hx])
  have ov : (AExpr.var "q_perm_v").ok L S = true := ok_var (by simp [hSd])
  have os : (AExpr.var "q_perm_s").ok L S = true := ok_var (by simp [hSd])
  have hK : ∀ x : String, x ≠ "q_perm_off" → look K x = none →
      look (("q_perm_off", BitVec.ofNat 256 (32 * j)) :: K) x = none := fun x hx hn => by
    rw [look_cons, ite_eq_right hx.symm]; exact hn
  have ho := List.mem_cons_self (a := ("q_perm_off", BitVec.ofNat 256 (32 * j))) (l := K)
  refine block_up E hS (xs := ["q_perm_s", "q_perm_v", "q_perm_off"]) (Nat.le_refl _) hs
    (fun q hq => (S1.keys q (List.mem_cons_of_mem _ hq)).2) ?_
  refine Acc.cons (known_ok (ok_op2 rfl (ok_var (hS.keys _ hj).1)) (stat_shl5 (holds_var hS hj)) f1
      (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S1 ?_ g2 (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S2 ?_ g3 (E.free (by decide)))
    (Acc.cons (Acc1.assign_keep (e := (pmulmod _ _ _).toAExpr) (ok_op3 (oo _ l1) (ok_op3 (ok_op3 ov
        (ok_op3 (data_ok E hN.beta hs) os hr) hr) (data_ok E hN.gamma hs) hr) hr)
      (by simp [l1]) (hK _ (by decide) k1) (E.free (by decide)))
    (Acc.cons (Acc1.assign_keep (e := (pmulmod _ _ _).toAExpr) (ok_op3 (oo _ l2) (ok_op3 (ok_op3 ov
        (oo _ l3) hr) (data_ok E hN.gamma hs) hr) hr)
      (by simp [l2]) (hK _ (by decide) k2) (E.free (by decide)))
    (Acc.cons (Acc1.assign_keep (e := (pmulmod _ _ _).toAExpr) (ok_op3 (oo _ l3) (oo _ hδ) hr)
      (by simp [l3]) (hK _ (by decide) k3) (E.free (by decide)))
    (Acc.nil (SLe.refl _ _)))))))
  · refine stack_at E (ok_op2 (ok_var (by simp [(hS.keys _ hv).1])) (ok_var (by simp))) ?_
      (by omega) hs
    exact stat_add' (holds_var S1 (List.mem_cons_of_mem _ hv)) (holds_var S1 ho)
  · refine stack_at E (ok_op2 (ok_var (by simp [(hS.keys _ hg).1])) (ok_var (by simp))) ?_
      (by omega) hs
    rw [Nat.mul_add, ← Nat.add_assoc]
    exact stat_add' (holds_var S2 (List.mem_cons_of_mem _ hg)) (holds_var S2 ho)

/-- **The loop over the columns of a set is accepted**, and keeps the state: from `lo`, the known
    value of `q_perm_start`, to `hi`, that of `q_perm_end`, which is at most the number of
    columns. -/
theorem cols_ok (E : Env L P.toMainMap R X P.fold)
    (hS : Around P.fold ns K) (hN : NamedWf R P) {lo hi : Nat}
    (hlo : ("q_perm_start", BitVec.ofNat 256 lo) ∈ K)
    (hhi : ("q_perm_end", BitVec.ofNat 256 hi) ∈ K)
    (hv : ("q_perm_vals", BitVec.ofNat 256 (P.stack + 32 * 0)) ∈ K)
    (hg : ("q_perm_sigmas", BitVec.ofNat 256 (P.stack + 32 * p.n)) ∈ K) (hδ : "delta" ∈ ns)
    (hfr : ∀ x ∈ ["q_perm_j", "q_perm_off", "q_perm_v", "q_perm_s"], x ∉ ns)
    (hl : ∀ x ∈ ["q_perm_left", "q_perm_right", "q_perm_delta_pow"], x ∈ ns ∧ look K x = none)
    (h1 : lo ≤ hi) (h2 : hi ≤ p.n) (hd : 2 * p.n ≤ d) (hs : d ≤ R.nst) :
    Acc1 (qC L F) fs (GS L R X ns K d)
      (PCode.forN (hi - lo) [.letE "q_perm_j" (pv "q_perm_start")]
        (.op2 .lt (pv "q_perm_j") (pv "q_perm_end"))
        (fun _ => [.assign "q_perm_j" (padd (pv "q_perm_j") (pd 1))])
        (fun t => permColPC P p (lo + t)) .line).toACode
      (GS L R X ns K d) := by
  have fj := hfr "q_perm_j" (by decide)
  have hsm := stack_small E hs
  refine upLoop_ok E hS (fun _ => d) fj (by decide) (ok_var (hS.keys _ hlo).1) (holds_var hS hlo)
    (fun _ _ => ok_var (List.mem_cons_of_mem _ (hS.keys _ hhi).1)) (fun j _ => ?_) (by omega)
    (fun _ => erase_same rfl) fun j hj => ?_
  · rw [Nat.add_sub_cancel' h1]
    exact holds_var (hS.known fj _) (List.mem_cons_of_mem _ hhi)
  · refine col_ok E (hS.known fj _) hN List.mem_cons_self (List.mem_cons_of_mem _ hv)
      (List.mem_cons_of_mem _ hg) (List.mem_cons_of_mem _ hδ) (fun x hx => ?_) (fun x hx => ?_)
      (by omega) hd hs
    · refine fun hc => (List.mem_cons.mp hc).elim (fun e => ?_) (hfr x (List.mem_cons_of_mem _ hx))
      subst e; exact absurd hx (by decide)
    · refine ⟨List.mem_cons_of_mem _ (hl x hx).1, ?_⟩
      rw [look_cons, ite_eq_right ?_]
      · exact (hl x hx).2
      · rintro rfl; exact absurd hx (by decide)

/-- The code of set `s`: the body of the loop in `permSetsPC`. -/
def setPC (P : NativePlan) (p : PermPlan) (s : Nat) : List PCode :=
  match permSetsPC P p with
  | [_, .forN _ _ _ _ body _] => body s
  | _ => []

/-- It has the same text for every set. -/
theorem set_erase (P : NativePlan) (p : PermPlan) (s : Nat) :
    emitL (toACodeL (setPC P p s)) = emitL (toACodeL (setPC P p 0)) := by
  obtain ⟨m, a, b, c, d, e, f, g, h, G⟩ := P
  cases G <;> rfl

/-- **One set of identity 4 is accepted**, and keeps the state: `q_perm_set` is known to be `s`. -/
theorem set_ok (E : Env L P.toMainMap R X P.fold)
    (H : Head P p ns K) (hN : NamedWf R P) (hp : PermWf R p)
    (hn : Folding.Has P.fold (p.first + 1 + 2 * p.m)) {s : Nat}
    (hsn : s < p.m) (hlo : s * p.chunk < p.n) :
    Acc1 (qC L F) fs (GS L R X ("q_perm_set" :: "q_perm_zn" :: "q_perm_eval" :: ns)
        (("q_perm_set", BitVec.ofNat 256 s) :: K) (p.kDelta + 1))
      (.block (toACodeL (setPC P p s)))
      (GS L R X ("q_perm_set" :: "q_perm_zn" :: "q_perm_eval" :: ns)
        (("q_perm_set", BitVec.ofNat 256 s) :: K) (p.kDelta + 1)) := by
  -- Strategy: the set's first column and the end of its range are known, before and after the cut;
  -- the three values are read from their tables; then the columns' loop, the fold, and the next
  -- power of `δ`. `X` is the scope up to the end of the range, `Y` that with the three values.
  have hs : p.kDelta + 1 ≤ R.nst := hp.room
  have hkd : p.kDelta = 2 * p.n + p.m + p.m + (p.m - 1) := rfl
  have hsm := stack_small E hs
  have hch := hp.chunk.2
  obtain ⟨⟨hde, hv, hg, hz⟩, ⟨hzn, -, hb⟩, hnc, -, hcl, hdc⟩ := H.known
  have S2 := (H.toAround.cons "q_perm_eval").cons "q_perm_zn"
  have S3 := S2.known (H.new (x := "q_perm_set") ["q_perm_zn", "q_perm_eval"] (by decide))
    (BitVec.ofNat 256 s)
  have f1 := H.new (x := "q_perm_start") ["q_perm_set", "q_perm_zn", "q_perm_eval"] (by decide)
  have S4 := S3.known f1 (BitVec.ofNat 256 (s * p.chunk))
  have f2 := H.new (x := "q_perm_end") ["q_perm_start", "q_perm_set", "q_perm_zn", "q_perm_eval"]
    (by decide)
  have S5 := S4.known f2 (BitVec.ofNat 256 (s * p.chunk + p.chunk))
  have S6 := S4.known f2 (BitVec.ofNat 256 (min (s * p.chunk + p.chunk) p.n))
  have fl := H.new (x := "q_perm_left") ["q_perm_end", "q_perm_start", "q_perm_set", "q_perm_zn",
    "q_perm_eval"] (by decide)
  have fr := H.new (x := "q_perm_right") ["q_perm_left", "q_perm_end", "q_perm_start",
    "q_perm_set", "q_perm_zn", "q_perm_eval"] (by decide)
  have fd := H.new (x := "q_perm_delta_pow") ["q_perm_right", "q_perm_left", "q_perm_end",
    "q_perm_start", "q_perm_set", "q_perm_zn", "q_perm_eval"] (by decide)
  simp only [List.cons_append, List.nil_append] at f1 f2 fl fr fd
  have S7 := S6.cons "q_perm_left"
  have S8 := S7.cons "q_perm_right"
  have S9 := S8.cons "q_perm_delta_pow"
  have nx : ∀ x ∈ ["q_perm_left", "q_perm_right", "q_perm_delta_pow"], look
      (("q_perm_end", BitVec.ofNat 256 (min (s * p.chunk + p.chunk) p.n)) ::
        ("q_perm_start", BitVec.ofNat 256 (s * p.chunk)) :: ("q_perm_set", BitVec.ofNat 256 s) ::
        K) x = none := fun x hx => S6.look_none (H.new ["q_perm_end", "q_perm_start",
    "q_perm_set", "q_perm_zn", "q_perm_eval"] (by revert x; decide))
  have up : ∀ {q a b c}, q ∈ K → q ∈ a :: b :: c :: K := fun hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  have inN : ∀ {x v}, (x, v) ∈ K → x ∈ ns := fun hq => (H.keys _ hq).1
  have hset := holds_var S6 (x := "q_perm_set") (n := s) (by simp)
  have hr := ok_var (L := L) (S := GS L R X _ (("q_perm_end", BitVec.ofNat 256
    (min (s * p.chunk + p.chunk) p.n)) :: ("q_perm_start", BitVec.ofNat 256 (s * p.chunk)) ::
    ("q_perm_set", BitVec.ofNat 256 s) :: K) (p.kDelta + 1)) S9.hr
  have hold := stack_at (d := p.kDelta + 1) E
    (ok_var (List.mem_append_right ["q_perm_delta_pow", "q_perm_right", "q_perm_left",
      "q_perm_end", "q_perm_start", "q_perm_set", "q_perm_zn", "q_perm_eval"] (inN hb)))
    (holds_var S9 (up hb)) (Nat.lt_succ_self _) hs
  refine block_up E S3 (xs := ["q_perm_delta_pow", "q_perm_right", "q_perm_left", "q_perm_end",
    "q_perm_start"]) (Nat.le_refl _) hs
    (fun q hq => (S6.keys q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))).2) ?_
  rw [show setPC P p s =
    _ ++ foldPC P ⟨p.first + 1 + p.m, some ("q_perm_set", s)⟩ "q_perm_eval" ++ _ from rfl,
    toACodeL_append, toACodeL_append, List.append_assoc]
  refine Acc.append (Acc.cons (known_ok (ok_op2 (ok_var (by simp)) (ok_var (by simp [inN hcl])))
      (stat_mul (holds_var S3 (List.mem_cons_self ..))
        (holds_var S3 (List.mem_cons_of_mem _ hcl))) f1 (E.free (by decide)))
    (Acc.cons (known_ok (ok_op2 (ok_var (by simp)) (ok_var (by simp [inN hcl]))) (stat_add'
      (holds_var S4 (List.mem_cons_self ..)) (holds_var S4 (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hcl)))) f2 (E.free (by decide)))
    (Acc.cons (cut_ok S5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hnc)) (E.free (by decide))
      (by omega) (by omega))
    (Acc.cons (Acc1.letE_new S6 (tab_ok E S6 (e := pv "q_perm_set") (up hzn) (ok_var (by simp)) hset
      ?_ hs) fl (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S7 (tab_ok E S7 (e := pv "q_perm_set") (up hz) (ok_var (by simp)) hset
      ?_ hs) fr (E.free (by decide)))
    (Acc.cons (Acc1.letE_new S8 (stack_at E (ok_var (by simp [inN hb])) (holds_var S8 (up hb))
      (Nat.lt_succ_self _) hs) fd (E.free (by decide)))
    (Acc.cons (cols_ok E S9 hN (by simp) (List.mem_cons_self ..) (up hv) (up hg)
      (by simp [inN hde]) ?_ (fun x hx => ⟨?_, nx x hx⟩) (by omega) (by omega) (by omega) hs)
    (Acc.cons (Acc1.assign_keep (x := "q_perm_eval") ?_ (by simp) ?_ (E.free (by decide)))
    (Acc.nil (SLe.refl _ _))))))))))
    (Acc.append (familyFold_ok E S9 (s := ⟨p.first + 1 + p.m, some ("q_perm_set", s)⟩)
        (hn.loop (by omega)) (fun i h => by cases h; exact ⟨by simp, holds_var S9 (by simp)⟩)
        (by simp) hs)
      (Acc.cons (stack_reput E ?_ ?_ ?_ (Nat.lt_succ_self _) hs) (Acc.nil (SLe.refl _ _))))
  · simp only [PermPlan.kNext, PermPlan.kCur]; omega
  · simp only [PermPlan.kCur]; omega
  · exact fun x hx => H.new ["q_perm_delta_pow", "q_perm_right", "q_perm_left", "q_perm_end",
      "q_perm_start", "q_perm_set", "q_perm_zn", "q_perm_eval"] (by revert x; decide)
  · revert x; simp
  · exact ok_op3 (ok_op3 rfl (ok_op2 hr (ok_op3 (data_ok E hN.lLast hs)
      (data_ok E hN.lBlind hs) hr)) hr)
      (ok_op3 (ok_var (by simp)) (ok_op2 hr (ok_var (by simp))) hr) hr
  · simp only [look_cons, String.reduceEq, ite_false]
    exact H.look_none (H.fresh _ (by decide))
  · exact ok_var (by simp [inN hb])
  · exact holds_var S9 (up hb)
  · exact ok_op3 hold (ok_var (by simp [inN hdc])) hr

/-- **Identity 4 is accepted**: the word of `β δ^(chunk·s) x` is written, then the loop over the
    sets keeps the state. -/
theorem sets_ok (E : Env L P.toMainMap R X P.fold)
    (H : Head P p ns K) (hN : NamedWf R P) (hp : PermWf R p)
    (hn : Folding.Has P.fold (p.first + 1 + 2 * p.m)) :
    Acc (qC L F) fs (GS L R X ("q_perm_zn" :: "q_perm_eval" :: ns) K p.kDelta)
      (toACodeL (permSetsPC P p))
      (GS L R X ("q_perm_zn" :: "q_perm_eval" :: ns) K (p.kDelta + 1)) := by
  -- Strategy: the store makes the last word of the scratch meaningful; the loop is `set_ok`. Set
  -- `s` starts below `n` because there are `⌈n / chunk⌉` sets.
  have hs : p.kDelta + 1 ≤ R.nst := hp.room
  have hkd : p.kDelta = 2 * p.n + p.m + p.m + (p.m - 1) := rfl
  have hsm := stack_small E hs
  obtain ⟨-, ⟨-, -, hb⟩, -⟩ := H.known
  have hbn := (H.keys _ hb).1
  have S2 := (H.toAround.cons "q_perm_eval").cons "q_perm_zn"
  have fs := H.new (x := "q_perm_set") ["q_perm_zn", "q_perm_eval"] (by decide)
  refine Acc.cons (stack_put E (ok_var (by simp [hbn])) (holds_var S2 hb)
      (ok_op3 (data_ok E hN.beta (by omega)) (data_ok E hN.x (by omega)) (ok_var S2.hr)) hs)
    (Acc.cons (upLoop_ok (a := 0) (body := setPC P p) E S2 (fun _ => p.kDelta + 1) fs (by decide)
      rfl rfl (fun _ _ => rfl) (fun _ _ => congrArg (some ∘ BitVec.ofNat 256) (Nat.zero_add _).symm)
      (by omega) (fun s => erase_same (set_erase P p s)) fun s hsn => ?_) (Acc.nil (SLe.refl _ _)))
  rw [Nat.zero_add]
  refine set_ok E H hN hp hn hsn ?_
  have h1 : p.m * p.chunk ≤ p.n + p.chunk - 1 := by
    rw [PermPlan.m, hp.sets]; exact Nat.div_mul_le_self _ _
  have h2 : (s + 1) * p.chunk ≤ p.m * p.chunk := Nat.mul_le_mul_right _ hsn
  have := hp.chunk.1
  rw [Nat.add_mul, Nat.one_mul] at h2; omega

end

end Midfall.Proofs.Coverage.Qvm.Perm
