import Midfall.Gen.Plan.Direct.Functions
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Sections.Direct.Writes

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Helpers: the three helpers of the gates

## Purpose
The gates call three helpers: `sum_exprs` (a dot product of coefficients and a vector),
`sum_exprs_by_degree` (the same with a table of products) and `pair_wise_prod_by_degree` (which
fills such a table). Each call has the helper's body with its own annotations. This file proves that
the check accepts the body of every call, and that all of them print the body in the table of
functions. Layer: coverage (SPEC §3, §11).

## Main definitions
* `PExpr.yul`: the Yul expression of a decorated expression.

## Main statements
* `sumBody_ok`, `degreeBody_ok`: **the two sums, called inside an expression.**
* `productBody_ok`: **the table of products.**
* `sumBody_erase`, `degreeBody_erase`, `productBody_erase`: **the body of every call prints the body
  in the table.**

## Proof strategy
All three are lines `s := [s +] a_i * b_i`. The check knows the addresses in the parameters, so it
knows each `add(a, 32·i)`; the word there is readable by hypothesis. No line gives a name a new
known value, so every line starts from the same bound (`dot_pure`, `dot_ok`). The table has one such
sum and one store for each entry; the invariant is that the first `k` entries are written.

The annotations of a load (region and number) and of a word of the key's table (its value) are not
printed, so a line prints a function of its place and its two operands (`dot_yul`).

## Assumptions
None beyond `Fits` and what can be read, which are hypotheses.

## Not covered
Which words a call reads: `Sections/Direct/Tree.lean` and `Sections/Direct/Gates.lean`.

## References
`Midfall/Gen/Plan/Direct/Tree.lean`, `Midfall/Gen/Plan/Direct/Functions.lean`; PLAN §3, decision
107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm Midfall.Proofs.Lowering
open Midfall.Proofs.Quotient.Direct

/-! ### The operands -/

section
variable {L : Layout} {S : DSet} {ns : List String} {K : List (String × U256)}

/-- The address `a + 32·i` of a word, from a parameter `a`. -/
theorem at_ok {a : String} {A i : Nat} (ha : a ∈ ns) (hK : look K a = some (BitVec.ofNat 256 A)) :
    (if i = 0 then pv a else padd (pv a) (pm (32 * i))).toAExpr.ok L (lb ns K S) = true ∧
    (if i = 0 then pv a else padd (pv a) (pm (32 * i))).toAExpr.stat K =
      some (BitVec.ofNat 256 (A + 32 * i)) := by
  split
  · next h => subst h; exact ⟨by simp [PExpr.toAExpr, AExpr.ok, ha], by simp [PExpr.toAExpr,
      AExpr.stat, hK]⟩
  · exact ⟨by simp [PExpr.toAExpr, AExpr.ok, ha], by
      simp [PExpr.toAExpr, AExpr.stat, hK, Op2.eval, BitVec.ofNat_add]⟩

/-- **Word `i` of a vector or a table** whose address is in the parameter `a`. -/
theorem wordPX_ok {a : String} {A i n : Nat} {r : RegionName} (ha : a ∈ ns)
    (hK : look K a = some (BitVec.ofNat 256 A)) (h : Readable L S (A + 32 * i) (r, n)) :
    (wordPX a i r n).toAExpr.ok L (lb ns K S) = true :=
  h.ok (at_ok (i := i) ha hK).1 (at_ok (L := L) (S := S) ha hK).2

/-- **Coefficient `i` of a list** whose address is in the parameter `a`. -/
theorem romPX_ok {a : String} {A i w : Nat} (ha : a ∈ ns)
    (hK : look K a = some (BitVec.ofNat 256 A)) (h : RomAt L S (A + 32 * i) w) :
    (romPX a i w).toAExpr.ok L (lb ns K S) = true :=
  h.ok (at_ok (i := i) ha hK).1 (at_ok (L := L) (S := S) ha hK).2

/-- The modulus from the word where the section has put it. -/
theorem loadR_ok {p : ℕ} {D : Placed p} (h : Readable L S (D.msmAddr 1) ("msm", 1)) :
    (PExpr.load (pn "Q_R_MPTR" (D.msmAddr 1)) "msm" 1).toAExpr.ok L (lb ns K S) = true :=
  h.ok (by rfl) (by simp [PExpr.toAExpr, AExpr.stat])

/-! ### `s := ∑ c_i · x_i` -/

/-- Every line of a sum is accepted from the same bound. -/
theorem dot_line {ts : List (PExpr × PExpr)} (hs : "s" ∈ ns) (hr : "r" ∈ ns)
    (ht : ∀ t ∈ ts, t.1.toAExpr.ok L (lb ns K S) = true ∧ t.2.toAExpr.ok L (lb ns K S) = true) :
    ∀ x ∈ toACodeL (dotPC ts), ∃ e, x = .assign "s" e ∧ e.ok L (lb ns K S) = true := by
  intro x hx
  simp only [dotPC, toACodeL_map, List.mem_map] at hx
  obtain ⟨t, h1, rfl⟩ := hx
  obtain ⟨a1, a2⟩ := ht t.1 (List.fst_mem_of_mem_zipIdx h1)
  refine ⟨_, rfl, ?_⟩
  split
  · exact ok_op3 a1 a2 (ok_var hr)
  · exact ok_op3 (ok_var hs) (ok_op3 a1 a2 (ok_var hr)) (ok_var hr)

/-- **The lines of a sum in a helper that is called inside an expression.** -/
theorem dot_pure {ts : List (PExpr × PExpr)} (hs : "s" ∈ ns) (hr : "r" ∈ ns)
    (hf : L.varFree "s" = true) (hK : look K "s" = none)
    (ht : ∀ t ∈ ts, t.1.toAExpr.ok L (lb ns K S) = true ∧ t.2.toAExpr.ok L (lb ns K S) = true) :
    pureOk L (lb ns K S) (toACodeL (dotPC ts)) = true := by
  have h := dot_line hs hr ht
  generalize toACodeL (dotPC ts) = cs at h
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      obtain ⟨e, rfl, he⟩ := h c (by simp)
      exact pureOk_low he hs hf hK (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **The lines of a sum in a function that is called as a statement.** -/
theorem dot_ok {C : Ctx} {fs : Option (List String)} {ts : List (PExpr × PExpr)} (hs : "s" ∈ ns)
    (hr : "r" ∈ ns) (hf : C.L.varFree "s" = true) (hK : look K "s" = none)
    (ht : ∀ t ∈ ts, t.1.toAExpr.ok C.L (lb ns K S) = true ∧
      t.2.toAExpr.ok C.L (lb ns K S) = true) :
    Acc C fs (lb ns K S) (toACodeL (dotPC ts)) (lb ns K S) := by
  have h := dot_line hs hr ht
  generalize toACodeL (dotPC ts) = cs at h
  induction cs with
  | nil => exact Acc.nil (SLe.refl _ _)
  | cons c cs ih =>
      obtain ⟨e, rfl, he⟩ := h c (by simp)
      exact Acc.cons (Acc1.assign_low he hs hf (KLe.kset_fresh _ hK))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end

/-! ### The two sums -/

section
variable {p : ℕ} {L : Layout} {D : Placed p} {S : DSet}

/-- A parameter that is an address is not 0. -/
theorem barrier_stat {x : String} {A : Nat} {K : List (String × U256)}
    (hK : look K x = some (BitVec.ofNat 256 A)) (h0 : 0 < A) (hA : A < 2 ^ 256) :
    (AExpr.op1 .iszero (.var x)).stat K = some 0 :=
  stat_iszero_zero (a := .var x) hK h0 hA

/-- **The body of a sum is accepted**, for two parameters `coeffs` and `q` with the addresses `A`
    and `B`, if coefficient `i` is at `A + 32·i` in the key's table, the word `at i` is at
    `B + 32·i`, and the section has stored `r`. -/
theorem sums_ok {q : String} {rets args : List String} {f : String} {A B : Nat} {cs : List (Fr p)}
    {at' : Nat → RegionName × Nat} (hq : q ∉ ["coeffs", "s", "r"]) (hv : ∀ x, x ≠ "vk" →
      L.varFree x = true) (h0 : 0 < A) (hA : A < 2 ^ 256)
    (hr : Readable L S (D.msmAddr 1) ("msm", 1))
    (h1 : ∀ i (h : i < cs.length), RomAt L S (A + 32 * i) (cs[i]).val)
    (h2 : ∀ i < cs.length, Readable L S (B + 32 * i) (at' i)) :
    pureOk L (lb ["coeffs", q, "s"] [("coeffs", BitVec.ofNat 256 A), (q, BitVec.ofNat 256 B)] S)
      (toACodeL (barrierPC "coeffs" rets f args :: loadR D "r" ::
        dotPC (cs.zipIdx.map fun c =>
          (romPX "coeffs" c.2 c.1.val, wordPX q c.2 (at' c.2).1 (at' c.2).2)))) = true := by
  -- Strategy: the first line is an `if` whose condition is known to be 0; the second declares `r`;
  -- the rest is `dot_pure`, where term `i` reads coefficient `i` and word `i`.
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  obtain ⟨q1, q2, q3⟩ := hq
  have hst : (AExpr.op1 .iszero (.var "coeffs")).stat
      [("coeffs", BitVec.ofNat 256 A), (q, BitVec.ofNat 256 B)] = some 0 :=
    barrier_stat (by simp [look_cons]) h0 hA
  have k1 : look [("coeffs", BitVec.ofNat 256 A), (q, BitVec.ofNat 256 B)] "s" = none := by
    simp [look, q2]
  have k2 : look [("coeffs", BitVec.ofNat 256 A), (q, BitVec.ofNat 256 B)] "r" = none := by
    simp [look, q3]
  rw [toACodeL, toACodeL]
  have e : ∀ (S' : SState) (cs' : List ACode), pureOk L S'
      ((barrierPC "coeffs" rets f args).toACode :: cs') =
      ((AExpr.op1 .iszero (.var "coeffs")).ok L S' &&
        decide ((AExpr.op1 .iszero (.var "coeffs")).stat S'.K = some 0) && pureOk L S' cs') :=
    fun _ _ => rfl
  rw [e, hst]
  simp only [Bool.and_eq_true, decide_true, and_true]
  refine ⟨by simp [AExpr.ok], ?_⟩
  refine pureOk_let (loadR_ok hr) (by simp [Ne.symm q3]) (hv _ (by decide)) k2 ?_
  refine dot_pure (by simp) (by simp) (hv _ (by decide)) k1 fun t ht => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
  obtain ⟨-, hi, hci⟩ := List.mem_zipIdx hc
  simp only [Nat.zero_add, Nat.sub_zero] at hi hci
  exact ⟨romPX_ok (A := A) (by simp) (by simp [look_cons]) (by rw [hci]; exact h1 _ hi),
    wordPX_ok (A := B) (by simp) (by simp [look_cons, Ne.symm q1]) (h2 _ hi)⟩

/-- **`sum_exprs` inside an expression.** `A` is the address of the coefficients, `B` the one of the
    vector. -/
theorem sumBody_ok {A B : Nat} {cs : List (Fr p)} {at' : Nat → RegionName × Nat}
    (hv : ∀ x, x ≠ "vk" → L.varFree x = true) (h0 : 0 < A) (hA : A < 2 ^ 256)
    (hr : Readable L S (D.msmAddr 1) ("msm", 1))
    (h1 : ∀ i (h : i < cs.length), RomAt L S (A + 32 * i) (cs[i]).val)
    (h2 : ∀ i < cs.length, Readable L S (B + 32 * i) (at' i)) :
    pureOk L (lb ["coeffs", "exprs", "s"]
      [("coeffs", BitVec.ofNat 256 A), ("exprs", BitVec.ofNat 256 B)] S)
      (toACodeL (sumBody D cs at')) = true :=
  sums_ok (by decide) hv h0 hA hr h1 h2

/-- **`sum_exprs_by_degree` inside an expression.** `A` is the address of the coefficients, `B` the
    one of the table. -/
theorem degreeBody_ok {A B : Nat} {cs : List (Fr p)} {at' : Nat → Nat}
    (hv : ∀ x, x ≠ "vk" → L.varFree x = true) (h0 : 0 < A) (hA : A < 2 ^ 256)
    (hr : Readable L S (D.msmAddr 1) ("msm", 1))
    (h1 : ∀ i (h : i < cs.length), RomAt L S (A + 32 * i) (cs[i]).val)
    (h2 : ∀ i < cs.length, Readable L S (B + 32 * i) ("msm", at' i)) :
    pureOk L (lb ["coeffs", "t", "s"]
      [("coeffs", BitVec.ofNat 256 A), ("t", BitVec.ofNat 256 B)] S)
      (toACodeL (degreeBody D cs at')) = true :=
  sums_ok (at' := fun i => ("msm", at' i)) (by decide) hv h0 hA hr h1 h2

/-- **`pair_wise_prod_by_degree` fills the table `t`.** `X` and `Y` are the addresses of the two
    vectors, `xs i` and `ys j` their words, which can be read whatever is written of the table. -/
theorem productBody_ok {C : Ctx} {z y : Nat} {As : List (Area (Fr p))} (h : Fits C.L D)
    (hy : y ≤ D.P.m) {t : Nat × Limbs (Fr p) × Limbs (Fr p)} (ht : Area.tab t ∈ D.areas)
    {nx ny X Y : Nat} {xs ys : Nat → RegionName × Nat} (hn : nx + ny - 1 = (Area.tab t).size)
    (hx : ∀ S', Mem C.L D z y As S' → ∀ i < nx, Readable C.L S' (X + 32 * i) (xs i))
    (hy' : ∀ S', Mem C.L D z y As S' → ∀ i < ny, Readable C.L S' (Y + 32 * i) (ys i)) :
    AccM C (some ["t", "xs", "ys"]) ["t", "xs", "ys"]
      [("t", BitVec.ofNat 256 (D.tableAddr t)), ("xs", BitVec.ofNat 256 X),
        ("ys", BitVec.ofNat 256 Y)]
      (toACodeL (productBody D nx ny (D.tableAt t) xs ys)) (["s", "r"] ++ ["t", "xs", "ys"])
      [("t", BitVec.ofNat 256 (D.tableAddr t)), ("xs", BitVec.ofNat 256 X),
        ("ys", BitVec.ofNat 256 Y)]
      (Mem C.L D z y As)
      (fun S' => Mem C.L D z y As S' ∧ Part C.L D (.tab t) (Area.tab t).size S') := by
  -- Strategy: (1) the three lines before the entries: the `if` that never runs, `r`, `s`; (2) entry
  -- `k`: its sum reads limbs, its store writes word `k` of the table; (3) the statements in a row.
  set K0 : List (String × U256) := [("t", BitVec.ofNat 256 (D.tableAddr t)),
    ("xs", BitVec.ofNat 256 X), ("ys", BitVec.ofNat 256 Y)] with hK0
  have o := h.order
  have kt : look K0 "t" = some (BitVec.ofNat 256 (D.tableAddr t)) := by simp [hK0, look_cons]
  have kx : look K0 "xs" = some (BitVec.ofNat 256 X) := by simp [hK0, look_cons]
  have ky : look K0 "ys" = some (BitVec.ofNat 256 Y) := by simp [hK0, look_cons]
  have ks : look K0 "s" = none := by simp [hK0, look]
  have kr : look K0 "r" = none := by simp [hK0, look]
  have e1 := area_end D ht
  have hA : D.tableAddr t = D.A.numer + 32 * D.areaAt (.tab t) := rfl
  -- (1)
  have b0 : ∀ D', Acc1 C (some ["t", "xs", "ys"]) (lb ["t", "xs", "ys"] K0 D')
      (barrierPC "t" [] (productName D nx ny) ["t", "xs", "ys"]).toACode
      (lb ["t", "xs", "ys"] K0 D') := fun D' =>
    Acc1.skip (ok_op1 (ok_var (by simp))) (barrier_stat kt (by omega) (by omega))
  -- (2)
  have step : ∀ k < nx + ny - 1, AccM C (some ["t", "xs", "ys"])
      (["s", "r"] ++ ["t", "xs", "ys"]) K0 (toACodeL (
        prePC [c' s!"T[{k}] = {" + ".intercalate ((pairsAt nx ny k).map fun q =>
          s!"xs[{q.1}]*ys[{q.2}]")}"] (dotPC ((pairsAt nx ny k).map fun q =>
            (wordPX "xs" q.1 (xs q.1).1 (xs q.1).2, wordPX "ys" q.2 (ys q.2).1 (ys q.2).2))) ++
        [.store (if k = 0 then pv "t" else padd (pv "t") (pm (32 * k))) "msm" (D.tableAt t k)
          (pv "s")])) (["s", "r"] ++ ["t", "xs", "ys"]) K0
      (fun S' => Mem C.L D z y As S' ∧ Part C.L D (.tab t) k S')
      (fun S' => Mem C.L D z y As S' ∧ Part C.L D (.tab t) (k + 1) S') := by
    intro k hk S' hS'
    have a := at_ok (L := C.L) (S := S') (i := k) (ns := ["s", "r"] ++ ["t", "xs", "ys"])
      (by simp) kt
    refine ⟨S'.write C.L "msm" (D.areaAt (.tab t) + k) 1, ?_,
      hS'.1.write_area h hy ht (by omega), hS'.2.write h⟩
    rw [toACodeL_append, toACodeL_prePC]
    refine Acc.append (dot_ok (by simp) (by simp) (h.free (by decide)) ks fun u hu => ?_)
      (Acc.cons (Acc1.storeS a.1 (by simp [PExpr.toAExpr, AExpr.ok]) (by
        rw [a.2, h.addrs.2.2.2.2.2, Placed.tableAt, hA, Nat.mul_add, Nat.add_assoc]) ?_
          (h.isRom (by decide)) (DLe.refl _ _)) (Acc.nil (SLe.refl _ _)))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
      simp only [pairsAt, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
      obtain ⟨i, ⟨q1, q2, q3⟩, rfl⟩ := hq
      exact ⟨wordPX_ok (by simp) kx (hx _ hS'.1 _ q1), wordPX_ok (by simp) ky (hy' _ hS'.1 _ q3)⟩
    · have := h.area_room ht
      simp only [Placed.tableAt]
      omega
  -- (3)
  rw [productBody, toACodeL, toACodeL, toACodeL, toACodeL_flatMap, ← hn]
  refine AccM.cons (Q := Mem C.L D z y As) (fun D' hD => ⟨D', b0 D', hD⟩) ?_
  refine AccM.cons (ns' := ["r", "t", "xs", "ys"]) (K' := K0) (Q := Mem C.L D z y As)
    (fun D' hD => ⟨D', Acc1.letE_low (loadR_ok (hD.read_r h)) (by simp) (h.free (by decide))
      (KLe.kset_fresh _ kr), hD⟩) ?_
  refine AccM.cons (Q := fun S' => Mem C.L D z y As S' ∧ Part C.L D (.tab t) 0 S')
    (fun D' hD => ⟨D', Acc1.let0 (by simp) (h.free (by decide)) ks, hD, Part.zero⟩) ?_
  exact AccM.range _ (fun k S' => Mem C.L D z y As S' ∧ Part C.L D (.tab t) k S') _ step

end

/-! ### What the bodies print -/

/-- The Yul expression of a decorated expression. -/
def PExpr.yul (e : PExpr) : Expr EVM.Op := e.toAExpr.toYul

/-- What one statement for each element of a list prints. -/
theorem emitL_map {α : Type} (g : α → ACode) : ∀ l : List α,
    emitL (l.map g) = l.flatMap fun a => (g a).emit
  | [] => rfl
  | a :: l => by simp only [List.map_cons, emitL, emitL_map g l, List.flatMap_cons]

/-- What several statements for each element of a list print. -/
theorem emitL_flatMap {α : Type} (g : α → List ACode) : ∀ l : List α,
    emitL (l.flatMap g) = l.flatMap fun a => emitL (g a)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, emitL_append, emitL_flatMap g l]

/-- **A sum prints a function of its operands' Yul**: operands with the same Yul give the same
    lines. -/
theorem dot_yul {ts ts' : List (PExpr × PExpr)}
    (h : ts.map (fun t => (PExpr.yul t.1, PExpr.yul t.2)) =
      ts'.map fun t => (PExpr.yul t.1, PExpr.yul t.2)) :
    emitL (toACodeL (dotPC ts)) = emitL (toACodeL (dotPC ts')) := by
  -- Strategy: both are one map over the numbered list of the operands' Yul.
  have key : ∀ us : List (PExpr × PExpr), emitL (toACodeL (dotPC us)) =
      (us.map fun t => (PExpr.yul t.1, PExpr.yul t.2)).zipIdx.flatMap fun t =>
        [.assign ["s"] (if t.2 = 0 then .builtin .mulmod [t.1.1, t.1.2, .var "r"]
          else .builtin .addmod [.var "s", .builtin .mulmod [t.1.1, t.1.2, .var "r"],
            .var "r"])] := by
    intro us
    simp only [dotPC, toACodeL_map, emitL_map, List.zipIdx_map, List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    by_cases e : t.2 = 0 <;> simp [e, PCode.toACode, PExpr.toAExpr, ACode.emit, AExpr.toYul,
      PExpr.yul, Op3.yul]
  rw [key, key, h]

section
variable {p : ℕ} (D : Placed p)

/-- The terms of a sum print the same for all coefficients of the same number and all words. -/
theorem terms_yul (q : String) (cs : List (Fr p)) (at' at'' : Nat → RegionName × Nat) :
    (cs.zipIdx.map fun c => (romPX "coeffs" c.2 c.1.val, wordPX q c.2 (at' c.2).1 (at' c.2).2)).map
      (fun t => (PExpr.yul t.1, PExpr.yul t.2)) =
    ((List.replicate cs.length (0 : Fr p)).zipIdx.map fun c =>
      (romPX "coeffs" c.2 c.1.val, wordPX q c.2 (at'' c.2).1 (at'' c.2).2)).map
      (fun t => (PExpr.yul t.1, PExpr.yul t.2)) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_zipIdx]
  rfl

/-- **Every call of `sum_exprs` prints the function's body.** -/
theorem sumBody_erase (cs : List (Fr p)) (at' : Nat → RegionName × Nat) :
    SyntaxEq.stmtsBeq (emitL (toACodeL (sumBody D cs at'))) (sumPF D cs.length).sig.2.body =
      true := by
  have h := dot_yul (terms_yul "exprs" cs at' fun i => ("msm", i))
  have e : emitL (toACodeL (sumBody D cs at')) = (sumPF D cs.length).sig.2.body := by
    simp only [sumPF, PFn.sig, sumBody, toACodeL, emitL, h, List.length_replicate]
  rw [e]; exact stmtsBeq_refl _

/-- **Every call of `sum_exprs_by_degree` prints the function's body.** -/
theorem degreeBody_erase (cs : List (Fr p)) (at' : Nat → Nat) :
    SyntaxEq.stmtsBeq (emitL (toACodeL (degreeBody D cs at'))) (degreePF D cs.length).sig.2.body =
      true := by
  have h := dot_yul (terms_yul "t" cs (fun i => ("msm", at' i)) fun i => ("msm", i))
  have e : emitL (toACodeL (degreeBody D cs at')) = (degreePF D cs.length).sig.2.body := by
    simp only [degreePF, PFn.sig, degreeBody, toACodeL, emitL, h, List.length_replicate, id]
  rw [e]; exact stmtsBeq_refl _

/-- **Every call of `pair_wise_prod_by_degree` prints the function's body.** -/
theorem productBody_erase (nx ny : Nat) (ts : Nat → Nat) (xs ys : Nat → RegionName × Nat) :
    SyntaxEq.stmtsBeq (emitL (toACodeL (productBody D nx ny ts xs ys)))
      (productPF D (nx, ny)).sig.2.body = true := by
  -- Strategy: entry by entry; the sum of an entry is `dot_yul`, the store prints its address and
  -- `s`.
  have e : emitL (toACodeL (productBody D nx ny ts xs ys)) =
      (productPF D (nx, ny)).sig.2.body := by
    simp only [productPF, PFn.sig, productBody, toACodeL, emitL, toACodeL_flatMap, emitL_flatMap,
      toACodeL_append, emitL_append, toACodeL_prePC]
    congr 3
    refine List.flatMap_congr fun k _ => ?_
    congr 1
    refine dot_yul ?_
    rw [List.map_map, List.map_map]
    rfl
  rw [e]; exact stmtsBeq_refl _

end

end Midfall.Proofs.Coverage.Direct
