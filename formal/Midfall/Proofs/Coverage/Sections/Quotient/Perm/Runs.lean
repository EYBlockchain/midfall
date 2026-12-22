import Midfall.Proofs.Coverage.Sections.Quotient.Perm.Rules

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Perm.Runs: the tables of the permutation body

## Purpose
The permutation body copies evaluations into tables in its scratch: word by word, or with a loop
where the sources are evenly spaced. This file proves that the check accepts such a table. Layer:
coverage (SPEC §3).

## Main definitions
* `RunNames pfx ns`: the three names of the copy loops with prefix `pfx` are new and distinct.

## Main statements
* `runLength_spec`: the entries of a run are at evenly spaced addresses.
* `copyRun_ok`: **one copy loop** makes its words meaningful.
* `copyRuns_ok`: **a table**: from `d` meaningful scratch words to `d` and its length.

## Proof strategy
Induction along `copyRunsPC`. The tables are written in increasing order of the scratch, so the
meaningful words are always the first ones of the stack. In a loop every offset is a known number.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean` (`copyRunsPC`); Rust `quotient.rs` 1057-1140.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm.Perm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### Runs -/

/-- An entry printed at a number is the word at that address. -/
theorem addr?_some {e : CopyEntry} {a : Nat} (h : CopyEntry.addr? e = some a) :
    e = some (.at a) := by
  unfold CopyEntry.addr? at h
  split at h
  · cases h; rfl
  · cases h

/-- **Entry `i` of a run is at `src + i · stride`.** -/
theorem runLength_spec (stride : Nat) : ∀ (es : List CopyEntry) (src i : Nat),
    i < runLength stride src es → some (EvalWord.at (src + i * stride)) ∈ es
  | [], _, _, h => by simp [runLength] at h
  | e :: es, src, i, h => by
      rw [runLength] at h
      split at h
      · next he =>
          cases i with
          | zero => rw [Nat.zero_mul, Nat.add_zero, addr?_some he]; exact List.mem_cons_self
          | succ i =>
              have := runLength_spec stride es (src + stride) i (by omega)
              rw [show src + (i + 1) * stride = src + stride + i * stride by ring]
              exact List.mem_cons_of_mem _ this
      · exact absurd h (Nat.not_lt_zero _)

/-- A run is not longer than the list. -/
theorem runLength_le (stride : Nat) : ∀ (es : List CopyEntry) (src : Nat),
    runLength stride src es ≤ es.length
  | [], _ => Nat.le_refl _
  | e :: es, src => by
      rw [runLength, List.length_cons]
      split
      · have := runLength_le stride es (src + stride); omega
      · exact Nat.zero_le _

/-- **The names of the copy loops with prefix `pfx`** are new in the scope `ns`, and distinct. -/
structure RunNames (pfx : String) (ns : List String) : Prop where
  /-- The counter. -/
  i : pfx ++ "_i" ∉ ns
  /-- The destination's offset. -/
  dst : pfx ++ "_dst_off" ∉ ns
  /-- The source's offset. -/
  src : pfx ++ "_src_off" ∉ ns
  /-- They are distinct. -/
  ne : pfx ++ "_dst_off" ≠ pfx ++ "_i" ∧ pfx ++ "_src_off" ≠ pfx ++ "_i" ∧
    pfx ++ "_src_off" ≠ pfx ++ "_dst_off"

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {d : Nat} {m : MainMap}

/-- **One copy loop is accepted**: `n` words from `src`, `src + stride`, … to the scratch from word
    `k0 + k` on; the variable `dst` holds the address of word `k0`. -/
theorem copyRun_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m)
    (hS : Around ns K) {dst pfx : String} {k0 k src stride n : Nat} (hN : RunNames pfx ns)
    (hdst : dst ∈ ns) (hK : look K dst = some (BitVec.ofNat 256 (m.stack + 32 * k0)))
    (hsrc : ∀ i < n, DataAt cfg prog (src + i * stride)) (hn : k0 + k + n ≤ cfg.nstack) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K (k0 + k))
      (copyRunPC m.dataBase dst k0 k pfx src stride n).toACode
      (GS L cfg prog S0 ns K (k0 + k + n)) := by
  -- Strategy: one loop in a block. In iteration `j` the counter and both offsets are known, so the
  -- load is of data word `src + j · stride` and the store is into scratch word `k0 + k + j`.
  obtain ⟨hi, hd, hs, ne1, ne2, ne3⟩ := hN
  have hsm := stack_small h (Nat.le_trans (Nat.le_add_left n (k0 + k)) hn)
  refine block_up h hS (xs := []) (Nat.le_refl _) hn (fun p hp => (hS.keys p hp).2) (Acc.cons
    (upLoop_ok (a := 0) h hS (fun j => k0 + k + j) hi rfl rfl (fun _ _ => rfl)
      (fun _ _ => congrArg (some ∘ BitVec.ofNat 256) (Nat.zero_add n).symm) (by omega)
      (fun j => ?_) (fun j hj => ?_))
    (Acc.nil (SLe.refl _ _)))
  · refine erase_same ?_
    by_cases hst : stride = 0x20 <;> simp only [hst, ite_true, ite_false] <;> rfl
  rw [Nat.zero_add]
  have S1 := hS.known hi (BitVec.ofNat 256 j)
  have hd1 : pfx ++ "_dst_off" ∉ (pfx ++ "_i") :: ns := by
    simp only [List.mem_cons, not_or]; exact ⟨ne1, hd⟩
  have S2 := S1.known hd1 (BitVec.ofNat 256 (32 * j))
  have hs1 : pfx ++ "_src_off" ∉ (pfx ++ "_dst_off") :: (pfx ++ "_i") :: ns := by
    simp only [List.mem_cons, not_or]; exact ⟨ne3, ne2, hs⟩
  have S3 := S2.known hs1 (BitVec.ofNat 256 (j * stride))
  have hKm := look_mem hK
  refine block_up h S1 (xs := [pfx ++ "_src_off", pfx ++ "_dst_off"]) (Nat.le_refl _) (by omega)
    (fun p hp => (S3.keys p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).2) ?_
  refine Acc.cons (known_ok ?_ (stat_shl5 (holds_var S1 (by simp))) hd1 (S1.free h hd1))
    (Acc.cons (known_ok (n := j * stride) ?_ ?_ hs1 (S2.free h hs1)) (Acc.cons
      (stack_put h hm ?_ ?_ (data_at h hP hm ?_ ?_ (hsrc j hj)) (by omega))
      (Acc.nil (SLe.refl _ _))))
  · simp [PExpr.toAExpr, AExpr.ok]
  · split <;> simp [PExpr.toAExpr, AExpr.ok]
  · split
    · next e => rw [show j * stride = 32 * j by rw [e]; ring]; exact holds_var S2 (by simp)
    · exact stat_mul (holds_var S2 (by simp)) (stat_lit _)
  · simp [PExpr.toAExpr, AExpr.ok, hdst]
  · have := stat_add' (stat_add' (holds_var S3 (x := dst) (n := m.stack + 32 * k0) (by simp [hKm]))
      (stat_lit (32 * k))) (holds_var S3 (x := pfx ++ "_dst_off") (n := 32 * j) (by simp))
    rwa [show m.stack + 32 * k0 + 32 * k + 32 * j = m.stack + 32 * (k0 + k + j) by ring] at this
  · simp [PExpr.toAExpr, AExpr.ok]
  · exact stat_add' (stat_lit src) (holds_var S3 (by simp))

/-- **A table is accepted**: entry `k` of `es` goes to scratch word `k0 + k`. -/
theorem copyRuns_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog m)
    (hS : Around ns K) {dst pfx : String} {k0 : Nat} (hN : RunNames pfx ns)
    (hdst : dst ∈ ns) (hK : look K dst = some (BitVec.ofNat 256 (m.stack + 32 * k0))) :
    ∀ (fuel k : Nat) (es : List CopyEntry), es.length ≤ fuel →
      (∀ w, some w ∈ es → DataAt cfg prog w.addr) → k0 + k + es.length ≤ cfg.nstack →
      Acc (qC L F) none (GS L cfg prog S0 ns K (k0 + k))
        (toACodeL (copyRunsPC m.dataBase dst k0 pfx fuel k es))
        (GS L cfg prog S0 ns K (k0 + k + es.length))
  | 0, k, es, hl, _, _ => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)]; exact Acc.nil (SLe.refl _ _)
  | _ + 1, k, [], _, _, _ => Acc.nil (SLe.refl _ _)
  | fuel + 1, k, e :: es, hl, hw, hr => by
      -- Strategy: the first entry alone, or a run of `n ≥ 3` entries in one loop; the rest by
      -- induction.
      rw [List.length_cons] at hl hr ⊢
      have hone : Acc (qC L F) none (GS L cfg prog S0 ns K (k0 + k))
          (toACodeL (PCode.store (padd (pv dst) (pm (32 * k))) "stack" (k0 + k)
            (e.valPE m.dataBase) :: copyRunsPC m.dataBase dst k0 pfx fuel (k + 1) es))
          (GS L cfg prog S0 ns K (k0 + k + (es.length + 1))) := by
        rw [show k0 + k + (es.length + 1) = k0 + (k + 1) + es.length by ring]
        refine Acc.cons (stack_put h hm (by simp [PExpr.toAExpr, AExpr.ok, hdst]) ?_ ?_ (by omega))
          (copyRuns_ok h hP hm hS hN hdst hK fuel (k + 1) es (by omega)
            (fun w hw' => hw w (List.mem_cons_of_mem _ hw')) (by omega))
        · rw [Nat.mul_add, ← Nat.add_assoc]; exact stat_add' (stat_var hK) (stat_lit _)
        · cases e with
          | none => rfl
          | some w => exact data_ok h hP hm (hw w List.mem_cons_self)
      rw [copyRunsPC]
      split
      · next a b ha hb =>
          by_cases hn : (if a < b then runLength (b - a) a (e :: es) else 1) < 3
          · simp only [hn, ite_true]; exact hone
          have hab : a < b := by by_contra hab; simp [hab] at hn
          simp only [hab, ite_true] at hn ⊢
          simp only [hn, ite_false]
          have hle := runLength_le (b - a) (e :: es) a
          rw [List.length_cons] at hle
          have hrun := runLength_spec (b - a) (e :: es) a
          revert hn hle hrun
          generalize runLength (b - a) a (e :: es) = n
          intro hn hle hrun
          have hlen : (es.drop (n - 1)).length = es.length - (n - 1) := List.length_drop
          have := copyRuns_ok h hP hm hS hN hdst hK fuel (k + n) (es.drop (n - 1)) (by omega)
            (fun w hw' => hw w (List.mem_cons_of_mem _ (List.mem_of_mem_drop hw'))) (by omega)
          rw [hlen, show k0 + (k + n) + (es.length - (n - 1)) = k0 + k + (es.length + 1) by omega,
            ← Nat.add_assoc] at this
          exact Acc.cons (copyRun_ok h hP hm hS hN hdst hK
            (fun i hi => hw _ (hrun i hi)) (by omega)) this
      · exact hone

end

end Midfall.Proofs.Coverage.Qvm.Perm
