import Midfall.Proofs.Coverage.Sections.Quotient.LookupScratch

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.LookupProducts: from the factors to the two values

## Purpose
For a chunk of `k ≥ 2` inputs the lookup body computes, from the table of the factors `f_i + β`, the
product of all of them and the sum of the products without one. This file proves that the check
accepts that code. Layer: coverage (SPEC §3).

## Main definitions
* `lkLocal`: the names the body declares inside the blocks of the lookups.
* `Tabs`: the scope of those blocks, with the addresses of the three tables.

## Main statements
* `products_ok`: **the product and the sum are accepted**, from the table of factors.

## Proof strategy
One lemma per loop, each with the rule `count_ok`: the product (any `D`), the prefix products (the
second table grows from its first word), the suffix products (the third grows from its last word
down), the sum. Then the declarations and the two single stores between them.

## Assumptions
`2 ≤ k ≤ M` and `3 M ≤ nstack`: the tables fit in the stack region.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`productsPC`); Rust `quotient.rs:1652-1699`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-- The names that the blocks of the lookups declare, but for those of the emitter's lines. -/
def lkLocal : List String :=
  ["q_lookup_shared_i", "q_lookup_shared_off", "q_lookup_shared_tail",
   "q_lookup_shared_compressed", "q_lookup_product", "q_lookup_prod_i", "q_lookup_pref_i",
   "q_lookup_pref_prev", "q_lookup_suf_i", "q_lookup_suf_prev", "q_lookup_sum",
   "q_lookup_sum_i", "q_lookup_eval", "q_lookup_sum_h", "q_lookup_s_sum_h", "q_lookup_diff",
   "q_lookup_t_beta", "q_lookup_core"]

/-- **The scope of a lookup's block**: that of the body, with the addresses of the three tables of
    `M` words. -/
structure Tabs (m : MainMap) (M : Nat) (ns : List String) (K : List (String × U256)) : Prop where
  /-- The registers, and what is known. -/
  around : Around ns K
  /-- The table of factors. -/
  f : look K "q_lookup_f" = some (BitVec.ofNat 256 (m.stack + 32 * 0))
  /-- The table of prefix products. -/
  pre : look K "q_lookup_prefix" = some (BitVec.ofNat 256 (m.stack + 32 * M))
  /-- The table of suffix products. -/
  suf : look K "q_lookup_suffix" = some (BitVec.ofNat 256 (m.stack + 32 * (2 * M)))

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {m : MainMap} {M k : Nat}

/-- One more name, whose value is not known. -/
theorem Tabs.cons (T : Tabs m M ns K) (x : String) : Tabs m M (x :: ns) K :=
  ⟨T.around.cons x, T.f, T.pre, T.suf⟩

/-- A local name may be declared. -/
theorem Fit.lkFree (h : Fit L cfg prog) {x : String} (hx : x ∈ lkLocal) : L.varFree x = true :=
  h.varFree fun e => absurd (e ▸ hx : "vk" ∈ lkLocal) (by decide)

/-- Two different names: a known value is not hidden by that of the other. -/
theorem look_skip {x y : String} {v : U256} {o : Option U256} (hxy : x ≠ y)
    (h : look K y = o) : look ((x, v) :: K) y = o := by
  simpa only [look_cons, hxy, ite_false] using h

/-- The value just made known. -/
theorem look_head (x : String) (v : U256) : look ((x, v) :: K) x = some v := by
  simp only [look_cons, ite_true]

/-- **The product of all factors.** -/
theorem prodLoop_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (T : Tabs m M ns K)
    (hf : ∀ x ∈ lkLocal, x ∉ ns) (hk : k ≤ cfg.nstack) :
    Acc1 (qC L F) none (lb ("q_lookup_product" :: ns) K (Ds L cfg prog S0 [(0, k)]))
      (cloopPC k "q_lookup_prod_i" (pd k) fun n =>
        [.assign "q_lookup_product" (pmulmod (pv "q_lookup_product")
          (.load (lkAt "q_lookup_f" "q_lookup_prod_i") "stack" n) (pv "r"))]).toACode
      (lb ("q_lookup_product" :: ns) K (Ds L cfg prog S0 [(0, k)])) := by
  have hsm := h.small
  have e8 : cfg.endAddr (qlen prog) = cfg.stackAddr (qlen prog) + 32 * cfg.nstack := rfl
  have S1 := T.around.cons "q_lookup_product"
  have hi : "q_lookup_prod_i" ∉ "q_lookup_product" :: ns := by
    simpa using hf "q_lookup_prod_i" (by decide)
  refine count_ok (v := fun j => j) (fun _ => Ds L cfg prog S0 [(0, k)]) S1 hi
    (h.lkFree (by decide)) ⟨rfl, rfl⟩ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ⟨?_, ?_⟩) (fun _ => rfl)
    fun j hj => ?_
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head]
    rw [lt_eval_ofNat j k (by omega) (by omega)]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval, bv_add]
  · have S2 := S1.known hi (BitVec.ofNat 256 j)
    refine Acc1.block_to [] (Acc.cons (Acc1.assign_keep ?_ (by simp)
      (look_skip (by decide) (T.around.look_none (hf _ (by decide)))) (h.lkFree (by decide)))
      (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl S2.keys (DLe.refl _ _)
    have := tab_load (S0 := S0) (ws := [(0, k)]) (n := j) h hm S2 (look_skip (by decide) T.f)
      (look_head _ _) (by omega) (by simpa using hk) ⟨_, List.mem_cons_self, by omega⟩
    simp only [PExpr.toAExpr, AExpr.ok] at this ⊢
    simp [this, S2.hr]

/-- **The prefix products**: word `i` of the second table is the product of the factors below `i`.
    Before iteration `n` the words up to `n` are written. -/
theorem prefLoop_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (T : Tabs m M ns K)
    (hf : ∀ x ∈ ["q_lookup_pref_i", "q_lookup_pref_prev"], x ∉ ns)
    (hk2 : 2 ≤ k) (hkM : k ≤ M) (hM : 3 * M ≤ cfg.nstack) :
    Acc1 (qC L F) none (lb ns K (Ds L cfg prog S0 [(M, 0 + 1), (0, k)]))
      (PCode.forN (k - 1) [.letE "q_lookup_pref_i" (pd 1)]
        (.op2 .lt (pv "q_lookup_pref_i") (pd k))
        (fun _ => [.assign "q_lookup_pref_i" (padd (pv "q_lookup_pref_i") (pd 1))])
        (fun n =>
          [.letE "q_lookup_pref_prev" (.op2 .sub (pv "q_lookup_pref_i") (pd 1)),
           .store (lkAt "q_lookup_prefix" "q_lookup_pref_i") "stack" (M + (n + 1))
            (pmulmod (.load (lkAt "q_lookup_prefix" "q_lookup_pref_prev") "stack" (M + n))
              (.load (lkAt "q_lookup_f" "q_lookup_pref_prev") "stack" n) (pv "r"))]) .line).toACode
      (lb ns K (Ds L cfg prog S0 [(M, k - 1 + 1), (0, k)])) := by
  -- Strategy: `count_ok` with the counter `1 + n`; in the body the index before it is known.
  have hsm := h.small
  have e8 : cfg.endAddr (qlen prog) = cfg.stackAddr (qlen prog) + 32 * cfg.nstack := rfl
  have hi := hf "q_lookup_pref_i" (by decide)
  have hw : ∀ j < k, ∀ w ∈ [(M, j + 1), (0, k)], w.1 + w.2 ≤ cfg.nstack := by
    intro j hj w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only <;> omega
  refine count_ok (v := fun j => 1 + j) (fun j => Ds L cfg prog S0 [(M, j + 1), (0, k)]) T.around hi
    (h.lkFree (by decide)) ⟨rfl, rfl⟩ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ⟨?_, ?_⟩) (fun _ => rfl)
    fun j hj => ?_
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head]
    rw [lt_eval_ofNat _ k (by omega) (by omega), show decide (1 + j < k) = decide (j < k - 1) from
      decide_eq_decide.mpr (by omega)]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval, bv_add, Nat.add_assoc]
  · have S1 := T.around.known hi (BitVec.ofNat 256 (1 + j))
    have hp : "q_lookup_pref_prev" ∉ "q_lookup_pref_i" :: ns := by
      simpa using hf "q_lookup_pref_prev" (by decide)
    have S2 := S1.known hp (BitVec.ofNat 256 j)
    have c1 := tab_load (S0 := S0) (n := M + j) h hm S2 (look_skip (by decide)
      (look_skip (by decide) T.pre)) (look_head _ _) rfl (hw j (by omega))
      ⟨_, List.mem_cons_self, by simp only; omega⟩
    have c2 := tab_load (S0 := S0) (n := j) h hm S2 (look_skip (by decide)
      (look_skip (by decide) T.f)) (look_head _ _) (by omega) (hw j (by omega))
      ⟨(0, k), by simp, by simp only; omega⟩
    have hi2 : look (("q_lookup_pref_prev", BitVec.ofNat 256 j) ::
        ("q_lookup_pref_i", BitVec.ofNat 256 (1 + j)) :: K) "q_lookup_pref_i" =
        some (BitVec.ofNat 256 (1 + j)) := look_skip (by decide) (look_head _ _)
    have hpre := look_skip (x := "q_lookup_pref_prev") (v := BitVec.ofNat 256 j) (by decide)
      (look_skip (x := "q_lookup_pref_i") (v := BitVec.ofNat 256 (1 + j)) (by decide) T.pre)
    refine Acc1.block_to ["q_lookup_pref_prev"] (Acc.cons (Acc1.letE_known
      (v := BitVec.ofNat 256 j) (by simp [PExpr.toAExpr, AExpr.ok]) ?_ hp (h.lkFree (by decide)))
      (Acc.cons (word_store (ws' := [(M, j + 1 + 1), (0, k)]) h hm (lkAt_ok S2 hpre hi2) ?_ ?_
        (hw j (by omega)) (hw (j + 1) (by omega)) (by omega) ?_) (Acc.nil (SLe.refl _ _))))
      rfl rfl rfl rfl (fun p hp' => ⟨(S1.keys p hp').1, ?_⟩) (DLe.refl _ _)
    · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval]
      rw [bv_sub (by omega), show 1 + j - 1 = j by omega]
    · rw [lkAt_stat hpre hi2]
      congr 2; omega
    · simp only [PExpr.toAExpr, AExpr.ok] at c1 c2 ⊢
      simp [c1, c2, S2.hr]
    · rintro i ⟨w, hw', h1⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · by_cases e : i = M + (j + 1)
        · exact .inl e
        · exact .inr ⟨(M, j + 1), by simp, by simp only at h1 ⊢; omega⟩
      · exact .inr ⟨(0, k), by simp, h1⟩
    · exact look_skip (fun e => hp (e ▸ (S1.keys p hp').1)) (S1.keys p hp').2

/-- **The suffix products**: word `i` of the third table is the product of the factors above `i`.
    Before iteration `n` the last `n + 1` words are written. -/
theorem sufLoop_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (T : Tabs m M ns K)
    (hf : ∀ x ∈ ["q_lookup_suf_i", "q_lookup_suf_prev"], x ∉ ns)
    (hk2 : 2 ≤ k) (hkM : k ≤ M) (hM : 3 * M ≤ cfg.nstack) :
    Acc1 (qC L F) none
      (lb ns K (Ds L cfg prog S0 [(2 * M + (k - 1 - 0), 0 + 1), (M, k), (0, k)]))
      (PCode.forN (k - 1) [.letE "q_lookup_suf_i" (.op2 .sub (pd k) (pd 1))]
        (.op2 .gt (pv "q_lookup_suf_i") (pd 0))
        (fun _ => [.assign "q_lookup_suf_i" (.op2 .sub (pv "q_lookup_suf_i") (pd 1))])
        (fun n =>
          [.letE "q_lookup_suf_prev" (.op2 .sub (pv "q_lookup_suf_i") (pd 1)),
           .store (lkAt "q_lookup_suffix" "q_lookup_suf_prev") "stack" (2 * M + (k - 2 - n))
            (pmulmod
              (.load (lkAt "q_lookup_suffix" "q_lookup_suf_i") "stack" (2 * M + (k - 1 - n)))
              (.load (lkAt "q_lookup_f" "q_lookup_suf_i") "stack" (k - 1 - n)) (pv "r"))])
        .line).toACode
      (lb ns K (Ds L cfg prog S0
        [(2 * M + (k - 1 - (k - 1)), k - 1 + 1), (M, k), (0, k)])) := by
  -- Strategy: as `prefLoop_ok`, with the counter `k - 1 - n`, which does not wrap.
  have hsm := h.small
  have e8 : cfg.endAddr (qlen prog) = cfg.stackAddr (qlen prog) + 32 * cfg.nstack := rfl
  have hi := hf "q_lookup_suf_i" (by decide)
  have hw : ∀ j < k, ∀ w ∈ [(2 * M + (k - 1 - j), j + 1), (M, k), (0, k)],
      w.1 + w.2 ≤ cfg.nstack := by
    intro j hj w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only <;> omega
  refine count_ok (v := fun j => k - 1 - j)
    (fun j => Ds L cfg prog S0 [(2 * M + (k - 1 - j), j + 1), (M, k), (0, k)]) T.around hi
    (h.lkFree (by decide)) ⟨rfl, ?_⟩ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ⟨?_, ?_⟩) (fun _ => rfl)
    fun j hj => ?_
  · simp only [PExpr.toAExpr, AExpr.stat, Op2.eval]
    rw [bv_sub (by omega), Nat.sub_zero]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head]
    rw [show ∀ a b : U256, Op2.gt.eval a b = Op2.lt.eval b a from fun _ _ => rfl,
      lt_eval_ofNat 0 _ (by omega) (by omega), show decide (0 < k - 1 - j) = decide (j < k - 1) from
      decide_eq_decide.mpr (by omega)]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval]
    rw [bv_sub (by omega), Nat.sub_sub]
  · have S1 := T.around.known hi (BitVec.ofNat 256 (k - 1 - j))
    have hp : "q_lookup_suf_prev" ∉ "q_lookup_suf_i" :: ns := by
      simpa using hf "q_lookup_suf_prev" (by decide)
    have S2 := S1.known hp (BitVec.ofNat 256 (k - 2 - j))
    have hi2 : look (("q_lookup_suf_prev", BitVec.ofNat 256 (k - 2 - j)) ::
        ("q_lookup_suf_i", BitVec.ofNat 256 (k - 1 - j)) :: K) "q_lookup_suf_i" =
        some (BitVec.ofNat 256 (k - 1 - j)) := look_skip (by decide) (look_head _ _)
    have hsuf := look_skip (x := "q_lookup_suf_prev") (v := BitVec.ofNat 256 (k - 2 - j))
      (by decide)
      (look_skip (x := "q_lookup_suf_i") (v := BitVec.ofNat 256 (k - 1 - j)) (by decide) T.suf)
    have c1 := tab_load (S0 := S0) (n := 2 * M + (k - 1 - j)) h hm S2 hsuf hi2 rfl
      (hw j (by omega)) ⟨_, List.mem_cons_self, by simp only; omega⟩
    have c2 := tab_load (S0 := S0) (n := k - 1 - j) h hm S2 (look_skip (by decide)
      (look_skip (by decide) T.f)) hi2 (by omega) (hw j (by omega))
      ⟨(0, k), by simp, by simp only; omega⟩
    refine Acc1.block_to ["q_lookup_suf_prev"] (Acc.cons (Acc1.letE_known
      (v := BitVec.ofNat 256 (k - 2 - j)) (by simp [PExpr.toAExpr, AExpr.ok]) ?_ hp
      (h.lkFree (by decide)))
      (Acc.cons (word_store (ws' := [(2 * M + (k - 1 - (j + 1)), j + 1 + 1), (M, k), (0, k)]) h hm
        (lkAt_ok S2 hsuf (look_head _ _)) ?_ ?_
        (hw j (by omega)) (hw (j + 1) (by omega)) (by omega) ?_) (Acc.nil (SLe.refl _ _))))
      rfl rfl rfl rfl (fun p hp' => ⟨(S1.keys p hp').1, ?_⟩) (DLe.refl _ _)
    · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval]
      rw [bv_sub (by omega), show k - 1 - j - 1 = k - 2 - j by omega]
    · rw [lkAt_stat hsuf (look_head _ _)]
      congr 2; omega
    · simp only [PExpr.toAExpr, AExpr.ok] at c1 c2 ⊢
      simp [c1, c2, S2.hr]
    · rintro i ⟨w, hw', h1⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | hw'
      · by_cases e : i = 2 * M + (k - 2 - j)
        · exact .inl e
        · exact .inr ⟨(2 * M + (k - 1 - j), j + 1), by simp, by simp only at h1 ⊢; omega⟩
      · exact .inr ⟨w, List.mem_cons_of_mem _ (by simpa using hw'), h1⟩
    · exact look_skip (fun e => hp (e ▸ (S1.keys p hp').1)) (S1.keys p hp').2

/-- **The sum of the products of two words**, one of each table of products. -/
theorem sumLoop_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (T : Tabs m M ns K)
    (hf : ∀ x ∈ ["q_lookup_sum", "q_lookup_sum_i"], x ∉ ns)
    (hkM : k ≤ M) (hM : 3 * M ≤ cfg.nstack) :
    Acc1 (qC L F) none (lb ("q_lookup_sum" :: ns) K (Ds L cfg prog S0 [(2 * M, k), (M, k)]))
      (cloopPC k "q_lookup_sum_i" (pd k) fun n =>
        [.assign "q_lookup_sum" (.op3 .addmod (pv "q_lookup_sum")
          (pmulmod (.load (lkAt "q_lookup_prefix" "q_lookup_sum_i") "stack" (M + n))
            (.load (lkAt "q_lookup_suffix" "q_lookup_sum_i") "stack" (2 * M + n)) (pv "r"))
          (pv "r"))]).toACode
      (lb ("q_lookup_sum" :: ns) K (Ds L cfg prog S0 [(2 * M, k), (M, k)])) := by
  have hsm := h.small
  have e8 : cfg.endAddr (qlen prog) = cfg.stackAddr (qlen prog) + 32 * cfg.nstack := rfl
  have S1 := T.around.cons "q_lookup_sum"
  have hi : "q_lookup_sum_i" ∉ "q_lookup_sum" :: ns := by
    simpa using hf "q_lookup_sum_i" (by decide)
  have hw : ∀ w ∈ [(2 * M, k), (M, k)], w.1 + w.2 ≤ cfg.nstack := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only <;> omega
  refine count_ok (v := fun j => j) (fun _ => Ds L cfg prog S0 [(2 * M, k), (M, k)]) S1 hi
    (h.lkFree (by decide)) ⟨rfl, rfl⟩ (fun j hj => ⟨?_, ?_⟩) (fun j hj => ⟨?_, ?_⟩) (fun _ => rfl)
    fun j hj => ?_
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head]
    rw [lt_eval_ofNat j k (by omega) (by omega)]
  · simp [PExpr.toAExpr, AExpr.ok]
  · simp only [PExpr.toAExpr, AExpr.stat, look_head, Op2.eval, bv_add]
  · have S2 := S1.known hi (BitVec.ofNat 256 j)
    refine Acc1.block_to [] (Acc.cons (Acc1.assign_keep ?_ (by simp)
      (look_skip (by decide) (T.around.look_none (hf _ (by decide)))) (h.lkFree (by decide)))
      (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl S2.keys (DLe.refl _ _)
    have c1 := tab_load (S0 := S0) (n := M + j) h hm S2 (look_skip (by decide) T.pre)
      (look_head _ _) rfl hw ⟨(M, k), by simp, by simp only; omega⟩
    have c2 := tab_load (S0 := S0) (n := 2 * M + j) h hm S2 (look_skip (by decide) T.suf)
      (look_head _ _) rfl hw ⟨(2 * M, k), by simp, by simp only; omega⟩
    simp only [PExpr.toAExpr, AExpr.ok] at c1 c2 ⊢
    simp [c1, c2, S2.hr]

/-- **The product and the sum are accepted**: from the table of the `k` factors, to a scope with
    `q_lookup_product` and `q_lookup_sum`. -/
theorem products_ok (h : Fit L cfg prog) (hm : MapFits cfg prog m) (T : Tabs m M ns K)
    (hf : ∀ x ∈ lkLocal, x ∉ ns) (hk2 : 2 ≤ k) (hkM : k ≤ M) (hM : 3 * M ≤ cfg.nstack) :
    Acc (qC L F) none (GS L cfg prog S0 ns K k) (toACodeL (productsPC M k))
      (GS L cfg prog S0 ("q_lookup_sum" :: "q_lookup_product" :: ns) K 0) := by
  -- Strategy: the ranges written are, in turn: the factors; then the first prefix product, all
  -- prefix products; then the last suffix product, all suffix products. The factors are forgotten
  -- before the sum, and everything at the end.
  have T1 := T.cons "q_lookup_product"
  have n1 := hf "q_lookup_product" (by decide)
  have hsum : "q_lookup_sum" ∉ "q_lookup_product" :: ns := by
    simpa using hf "q_lookup_sum" (by decide)
  have hsl : ∀ {ws ws' : List (Nat × Nat)} {N : List String}, ws ⊆ ws' →
      (∀ w ∈ ws', w.1 + w.2 ≤ cfg.nstack) →
      SLe L (lb N K (Ds L cfg prog S0 ws)) (lb N K (Ds L cfg prog S0 ws')) := by
    intro ws ws' N hs hw
    exact ⟨rfl, KLe.refl _, ds_le h (fun w hm => hw w (hs hm)) hw
      fun i ⟨w, hm, hi⟩ => ⟨w, hs hm, hi⟩, .of_bot rfl rfl⟩
  have w0 : ∀ w ∈ [(0, k)], w.1 + w.2 ≤ cfg.nstack := by simp; omega
  have w1 : ∀ a ≤ k, ∀ w ∈ [(M, a), (0, k)], w.1 + w.2 ≤ cfg.nstack := by simp; omega
  have w2 : ∀ w ∈ [(2 * M + (k - 1 - 0), 0 + 1), (M, k), (0, k)], w.1 + w.2 ≤ cfg.nstack := by
    simp; omega
  have hpre := (T1.around.keys _ (look_mem T.pre)).1
  have hsuf := (T1.around.keys _ (look_mem T.suf)).1
  rw [productsPC]
  simp only [toACodeL]
  refine Acc.strengthen (S0 := lb ns K (Ds L cfg prog S0 [(0, k)])) ?_
    ⟨rfl, KLe.refl _, ds_dh h (by omega), .of_bot rfl rfl⟩
  refine Acc.cons (Acc1.letE_new T.around rfl n1 (h.lkFree (by decide))) ?_
  refine Acc.cons (prodLoop_ok h hm T hf (by omega)) ?_
  refine Acc.cons (word_store (ws' := [(M, 0 + 1), (0, k)]) h hm
    (by simpa only [PExpr.toAExpr, AExpr.ok, decide_eq_true_eq] using hpre) T.pre rfl w0
    (w1 1 (by omega)) (by omega) ?_) ?_
  · rintro i ⟨w, hw', h1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact .inl (by simp only at h1; omega)
    · exact .inr ⟨(0, k), by simp, h1⟩
  refine Acc.cons (prefLoop_ok h hm T1 (by simpa using ⟨hf "q_lookup_pref_i" (by decide),
    hf "q_lookup_pref_prev" (by decide)⟩) hk2 hkM hM) ?_
  rw [show k - 1 + 1 = k by omega]
  refine Acc.cons (word_store (ws' := [(2 * M + (k - 1 - 0), 0 + 1), (M, k), (0, k)])
    (n := 2 * M + (k - 1)) h hm
    (by simpa only [PExpr.toAExpr, AExpr.ok, Bool.and_true, decide_eq_true_eq] using hsuf) ?_ rfl
    (w1 k (Nat.le_refl k)) w2 (by omega) ?_) ?_
  · simp only [PExpr.toAExpr, AExpr.stat, T.suf, Op2.eval, bv_add]
    congr 2; omega
  · rintro i ⟨w, hw', h1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | hw'
    · exact .inl (by simp only at h1; omega)
    · exact .inr ⟨w, by simpa using hw', h1⟩
  refine Acc.cons (sufLoop_ok h hm T1 (by simpa using ⟨hf "q_lookup_suf_i" (by decide),
    hf "q_lookup_suf_prev" (by decide)⟩) hk2 hkM hM) ?_
  rw [show k - 1 - (k - 1) = 0 by omega, show k - 1 + 1 = k by omega]
  refine Acc.cons (Acc1.letE_new T1.around rfl hsum (h.lkFree (by decide))) ?_
  have w3 : ∀ w ∈ [(2 * M + 0, k), (M, k), (0, k)], w.1 + w.2 ≤ cfg.nstack := by simp; omega
  refine Acc.strengthen ?_ (hsl (ws := [(2 * M, k), (M, k)]) (by simp) w3)
  refine Acc.cons (sumLoop_ok h hm T1 (by simpa using ⟨hf "q_lookup_sum" (by decide),
    hf "q_lookup_sum_i" (by decide)⟩) hkM hM) (Acc.nil ?_)
  exact ⟨rfl, KLe.refl _, dh_ds h (by simp; omega), .of_bot rfl rfl⟩

end

end Midfall.Proofs.Coverage.Qvm
