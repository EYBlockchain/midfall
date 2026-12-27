import MidfallSecurity.Opening.Code.Base

/-!
# Opening.Code.Final: code lemma 5, what `finalCom` and `vCalc` return

* What this file is: chapter E §5, code lemma 5. `MultiPrepare.finalCom` (`MultiOpen.lean:231`) is a
  well-formed MSM of value `Π_i c4_i · qc_i + c4_m · f_com`, and `MultiPrepare.vCalc`
  (`MultiOpen.lean:246`) is `Σ_i c4_i u_i + c4_m f_eval`, `c4_i = weight F fc x4 i`: the code's two
  power streams of `x4` (R/05 §3.5 item 5) are both `weight F fc x4`. The main package's
  `Stages/OpeningMsm.lean` (`finalCom_ok`, `vCalc_ok`) is the completeness direction at `r`.
* Where it sits: imports `Opening/Code/Base`; used by `Opening/Guard`.
* Main declarations: `finalCom_sound`, `vCalc_sound`; the helpers `final_powers_eq` (both
  power streams are `weight`), `final_collapseSkip1_ok`, `final_foldl_add_sum`,
  `final_innerProduct_sum` (the last three copied from `Stages/OpeningMsm.lean`, at `p`).
* Status (2026-12-27, wave 2): proved (no `sorry`).
* What it does not do: the pairing input (`Opening/Guard`).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The code's two power streams are `weight`.** The `n` powers of `c` that `finalCom` and
    `vCalc` build (`MultiOpen.lean:240`, `:253`), cut or not according to the profile, are
    `weight F fc c 0, …, weight F fc c (n − 1)`. Proof: `powers c n` is `(range n).map (c ^ ·)`
    (`powers_go_eq`); `truncatedPowers` maps `truncate` over it. -/
theorem final_powers_eq (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ) :
    (if F.truncatedChallenges then truncatedPowers fc.numBits c n else powers c n) =
      (List.range n).map (weight F fc c) := by
  have hpow : powers c n = (List.range n).map fun i => c ^ i := by
    rw [powers, powers_go_eq]
    simp
  cases hb : F.truncatedChallenges <;> simp [weight, truncatedPowers, hb, hpow, Function.comp_def]

/-- **The collapse of every MSM but the first keeps every value** (`MultiOpen.lean:221`): on
    well-formed MSMs `collapseSkip1` does not panic, returns well-formed MSMs, and the values are
    those of the input, in order. The main package's `collapseSkip1_ok`
    (`Stages/OpeningMsm.lean`, at the prime `r`) at a general prime, with the same proof:
    `collapse_ok` on each MSM of the tail. -/
theorem final_collapseSkip1_ok : ∀ l : List (MSMKZG (Fr p) G₁), (∀ m ∈ l, m.Wf) →
    ∃ l', MultiPrepare.collapseSkip1 l = .ok l' ∧ (∀ m ∈ l', m.Wf) ∧
      l'.map MSMKZG.eval = l.map MSMKZG.eval
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | x :: xs, h => by
      -- The tail is mapped by `collapse`, which is `fromBase ∘ eval` on well-formed MSMs.
      have hm : ∀ l : List (MSMKZG (Fr p) G₁), (∀ m ∈ l, m.Wf) → l.mapM MSMKZG.collapse =
          (.ok (l.map fun m => MSMKZG.fromBase m.eval) : Except Fault _) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
            intro h
            rw [List.mapM_cons, collapse_ok (h a List.mem_cons_self),
              ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
            rfl
      refine ⟨x :: xs.map fun m => MSMKZG.fromBase m.eval, ?_, ?_, ?_⟩
      · change (do pure (x :: (← xs.mapM MSMKZG.collapse)) : Except Fault _) = _
        rw [hm xs fun m hm => h m (List.mem_cons_of_mem _ hm)]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact h _ List.mem_cons_self
        · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hm
          exact ⟨rfl, rfl⟩
      · simp [MSMKZG.eval, MSMKZG.fromBase]

/-- A sum from the left is the start plus the sum. -/
theorem final_foldl_add_sum (l : List (Fr p)) (t : Fr p) :
    l.foldl (fun acc x => acc + x) t = t + l.sum := by
  induction l generalizing t with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- **Rust's `inner_product` is a sum** (`Arith.lean:357`), when the zip of its two inputs is a
    given non-empty list `l` (for the empty zip Rust panics, `arithmetic.rs:272`). The main
    package's `innerProduct_sum` (`Stages/OpeningMsm.lean`, at the prime `r`) at a general prime,
    with the same proof. -/
theorem final_innerProduct_sum {a : Array (Fr p)} {s : List (Fr p)} (l : List (Fr p × Fr p))
    (hl : l ≠ []) (h : a.toList.zip s = l) :
    innerProduct a s = .ok (l.map fun x => x.1 * x.2).sum := by
  subst h
  unfold innerProduct
  cases h : a.toList.zip s with
  | nil => exact absurd h hl
  | cons b l => simp only [List.map_cons, final_foldl_add_sum, List.sum_cons]

/-- **Code lemma 5a (`finalCom`).**

    * In words: if `finalCom` succeeds on well-formed MSMs `qc`, its result `C` is well formed and
      `C.eval = (Π_i (weight x4 i) · qc_i.eval) · (weight x4 m) · fCom`, `m = qc.size`.
    * Hypotheses: `hw` (well formed; `buildQ_sound` gives it); `h`.
    * Does not say: anything for runs that fail.
    * Proof: the collapse keeps values (`final_collapseSkip1_ok`, from `collapse_ok`);
      `msmInnerProduct_eval`; the powers are `weight` (`final_powers_eq`). -/
theorem finalCom_sound (F : Features) (fc : FieldConsts (Fr p)) (qc : Array (MSMKZG (Fr p) G₁))
    (fCom : G₁) (x4 : Fr p) (C : MSMKZG (Fr p) G₁) (hw : ∀ m ∈ qc.toList, m.Wf)
    (h : MultiPrepare.finalCom F fc qc fCom x4 = .ok C) :
    C.Wf ∧ C.eval = (qc.toList.mapIdx fun i m => gsmul (weight F fc x4 i) m.eval).prod *
      gsmul (weight F fc x4 qc.size) fCom := by
  -- Strategy: (1) name `l`, the MSMs after the optional collapse (`final_collapseSkip1_ok`):
  -- well formed, with the values of `qc`; (2) `C` is `msmInnerProduct` of `l ++ [f_com]` and
  -- the weights `0 … m` (`final_powers_eq`); (3) `msmInnerProduct_eval` gives `C.Wf` and the
  -- value as a product over the zip; (4) the zip splits into the `m` entries of `l` and the one
  -- of `f_com`, and entry `i` of `l` has the value of entry `i` of `qc`.
  obtain ⟨l, hl, hlw, hle⟩ : ∃ l, (if F.truncatedChallenges then
      MultiPrepare.collapseSkip1 qc.toList else pure qc.toList) = .ok l ∧ (∀ m ∈ l, m.Wf) ∧
      l.map MSMKZG.eval = qc.toList.map MSMKZG.eval := by
    split
    · exact final_collapseSkip1_ok _ hw
    · exact ⟨_, rfl, hw, rfl⟩
  set fm : MSMKZG (Fr p) G₁ := MSMKZG.appendTerm MSMKZG.init 1 fCom .noLabel with hfm
  have hC : msmInnerProduct (l ++ [fm]).toArray
      ((List.range (qc.size + 1)).map (weight F fc x4)).toArray = C := by
    -- The `do` block puts the feature test outside a join point: split on the feature.
    unfold MultiPrepare.finalCom at h
    simp only [final_powers_eq] at h
    cases hb : F.truncatedChallenges <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hl h <;>
      rw [hl] at h <;> simpa only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] using h
  subst hC
  have hfw : fm.Wf := ⟨rfl, rfl⟩
  have hfe : fm.eval = fCom := by simp [hfm, MSMKZG.eval, MSMKZG.appendTerm, MSMKZG.init]
  have hlen : l.length = qc.size := by simpa using congrArg List.length hle
  obtain ⟨hCw, hCe⟩ := msmInnerProduct_eval (l ++ [fm]).toArray
    ((List.range (qc.size + 1)).map (weight F fc x4)).toArray (by
      intro m hm
      have hm' : m ∈ l ∨ m = fm := by simpa using hm
      rcases hm' with hm' | rfl
      · exact hlw m hm'
      · exact hfw)
  refine ⟨hCw, hCe.trans ?_⟩
  rw [List.toList_toArray, List.toList_toArray, List.range_succ, List.map_append,
    List.zip_append (by simp [hlen]), List.map_append, List.prod_append]
  congr 1
  · -- Entry `i` of the zip is `(l[i], weight i)`, and `l[i]` has the value of `qc[i]`.
    refine congrArg List.prod (List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_)
    have hi : i < l.length := by simp at h1; omega
    have e := List.getElem_of_eq hle (by simpa using hi)
    simp only [List.getElem_map] at e
    simp [List.getElem_zip, e]
  · simp [hfe]

/-- **Code lemma 5b (`vCalc`).**

    * In words: if `vCalc` succeeds, `v = Σ_i (weight x4 i) · u_i + (weight x4 m) · f_eval`,
      `m = us.length`.
    * Hypotheses: `h`.
    * Does not say: anything for runs that fail (`innerProduct` of nothing panics).
    * Proof: `innerProduct` is a sum over the zip (`final_innerProduct_sum`), which keeps every
      entry (`m + 1` powers, `final_powers_eq`). -/
theorem vCalc_sound (F : Features) (fc : FieldConsts (Fr p)) (us : List (Fr p)) (fe x4 v : Fr p)
    (h : MultiPrepare.vCalc F fc us fe x4 = .ok v) :
    v = (us.mapIdx fun i u => weight F fc x4 i * u).sum + weight F fc x4 us.length * fe := by
  -- Strategy: the `m + 1` powers are the weights `0 … m` (`final_powers_eq`); the zip of
  -- `us ++ [f_eval]` with them is the zip of `us` with the first `m`, then `(f_eval, weight m)`;
  -- `innerProduct` of a non-empty zip is the sum of the products (`final_innerProduct_sum`);
  -- entry `i` of the first part is `us[i] · weight i`.
  unfold MultiPrepare.vCalc at h
  simp only [final_powers_eq, List.size_toArray, List.length_append, List.length_singleton,
    List.range_succ, List.map_append, List.map_singleton] at h
  have hz : (us ++ [fe]).toArray.toList.zip
      ((List.range us.length).map (weight F fc x4) ++ [weight F fc x4 us.length]) =
      us.zip ((List.range us.length).map (weight F fc x4)) ++ [(fe, weight F fc x4 us.length)] := by
    rw [List.toList_toArray, List.zip_append (by simp)]
    rfl
  rw [final_innerProduct_sum _ (by simp) hz, Except.ok.injEq] at h
  rw [← h, List.map_append, List.sum_append]
  congr 1
  · refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    simp [List.getElem_zip, mul_comm]
  · simp [mul_comm]

end Midfall.Security.Opening
