import Midfall.Proofs.Coverage.Sections.Quotient.Perm.Sets

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Perm: the permutation body is accepted

## Purpose
The check accepts the generated body of the permutation argument, from the state of the generated
code to the same state: every name it declares is dropped at the end of its block, and the scratch
it writes is not relied on. Layer: coverage (SPEC §3; `docs/COVERAGE.md` §3).

## Main definitions
* `permNames`: the names the body declares, which must be new in the scope around it.

## Main statements
* `Perm.head_ok`: the constants.
* `Perm.tables_ok`: the five tables.
* `perm_ok`: **the permutation body is accepted.**

## Proof strategy
The body is one block of five parts, each with its own triple: the constants, the tables
(`Perm/Runs.lean`), and the identities (`Perm/Sets.lean`). The tables fill the scratch in order, up
to its last word, which `permSetsPC` writes.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the body computes: `Midfall/Proofs/Algebra/Meaning/Quotient`.

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust `quotient.rs` 1057-1140, 1358-1534.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-- **The names that the permutation body declares**: its eleven constants (`Perm.headVals`), those
    of the loops that fill the tables, those of the identities (`Perm.bodyNames`). -/
def permNames : List String :=
  ["delta", "q_perm_vals", "q_perm_sigmas", "q_perm_z_cur", "q_perm_z_next", "q_perm_z_last",
   "q_perm_delta_base_ptr", "q_perm_num_cols", "q_perm_num_sets", "q_perm_chunk_len",
   "q_perm_delta_chunk", "q_perm_val_load_i", "q_perm_val_load_dst_off",
   "q_perm_val_load_src_off", "q_perm_sigma_load_i", "q_perm_sigma_load_dst_off",
   "q_perm_sigma_load_src_off", "q_perm_z_cur_load_i", "q_perm_z_cur_load_dst_off",
   "q_perm_z_cur_load_src_off", "q_perm_z_next_load_i", "q_perm_z_next_load_dst_off",
   "q_perm_z_next_load_src_off", "q_perm_z_last_load_i", "q_perm_z_last_load_dst_off",
   "q_perm_z_last_load_src_off", "q_perm_eval", "q_perm_zn", "q_perm_i", "q_perm_cur",
   "q_perm_prev", "q_perm_set", "q_perm_start", "q_perm_end", "q_perm_left", "q_perm_right",
   "q_perm_delta_pow", "q_perm_j", "q_perm_off", "q_perm_v", "q_perm_s"]

namespace Perm

section
variable {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)}
  {ns : List String} {K : List (String × U256)} {d : Nat} {P : NativePlan} {p : PermPlan}

/-- **A list of constants is accepted**: the declarations of new and distinct names with known
    values. The last one is the innermost. -/
theorem lets_ok {m : MainMap} {G : Folding} (E : Env L m R X G) :
    ∀ (vs : List (String × Nat)) {ns : List String} {K : List (String × U256)}, 
    Around G ns K → (vs.map Prod.fst).Nodup → (∀ t ∈ vs, t.1 ∉ ns) →
    (∀ t ∈ vs, t.1 ≠ "vk") →
    Around G ((vs.map Prod.fst).reverse ++ ns)
        ((vs.map fun t => (t.1, BitVec.ofNat 256 t.2)).reverse ++ K) ∧
      Acc (qC L F) fs (GS L R X ns K d) (vs.map fun t => .letE t.1 (.lit t.2))
        (GS L R X ((vs.map Prod.fst).reverse ++ ns)
          ((vs.map fun t => (t.1, BitVec.ofNat 256 t.2)).reverse ++ K) d)
  | [], _, _, hS, _, _, _ => ⟨hS, Acc.nil (SLe.refl _ _)⟩
  | t :: vs, ns, K, hS, hnd, hnew, hv => by
      have ht := hnew t List.mem_cons_self
      rw [List.map_cons, List.nodup_cons] at hnd
      have := lets_ok E vs (hS.known ht (BitVec.ofNat 256 t.2)) hnd.2
        (fun u hu hc => (List.mem_cons.mp hc).elim (fun e => hnd.1 (e ▸ List.mem_map_of_mem hu))
          (hnew u (List.mem_cons_of_mem _ hu))) fun u hu => hv u (List.mem_cons_of_mem _ hu)
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨this.1,
        Acc.cons (known_ok rfl (stat_lit _) ht (E.free (hv t List.mem_cons_self))) this.2⟩

/-- The scope after the constants. -/
abbrev headNs (ns : List String) : List String := (permNames.take 11).reverse ++ ns

/-- The known values after the constants. -/
abbrev headK (P : NativePlan) (p : PermPlan) (K : List (String × U256)) : List (String × U256) :=
  ((headVals P p).map fun t => (t.1, BitVec.ofNat 256 t.2)).reverse ++ K

/-- The other names of the body are new after the constants. -/
theorem headNs_new (hfr : ∀ x ∈ permNames, x ∉ ns) {x : String}
    (hx : x ∈ permNames ∧ x ∉ (permNames.take 11).reverse) : x ∉ headNs ns := fun hc =>
  (List.mem_append.mp hc).elim hx.2 (hfr x hx.1)

/-- **The constants are accepted**, and known afterwards. -/
theorem head_ok (E : Env L P.toMainMap R X P.fold) (hS : Around P.fold ns K)
    (hfr : ∀ x ∈ permNames, x ∉ ns) :
    Head P p (headNs ns) (headK P p K) ∧
      Acc (qC L F) fs (GS L R X ns K d) (toACodeL (permHeadPC P p))
        (GS L R X (headNs ns) (headK P p K) d) := by
  have := lets_ok (F := F) (fs := fs) (d := d) E (headVals P p) hS
    (show (permNames.take 11).Nodup by decide)
    (fun t ht => hfr t.1 (List.mem_of_mem_take (i := 11) (List.mem_map_of_mem ht)))
    (fun t ht e => absurd (e ▸ List.mem_map_of_mem (f := Prod.fst) ht : "vk" ∈ permNames.take 11)
      (by decide))
  refine ⟨⟨this.1, fun t ht => List.mem_append_left _ (List.mem_reverse.mpr
    (List.mem_map_of_mem (f := fun t => (t.1, BitVec.ofNat 256 t.2)) ht)), fun x hx => ?_⟩, this.2⟩
  exact headNs_new hfr (by revert x; decide)

/-- **The five tables are accepted**: they fill the scratch but for its last word. -/
theorem tables_ok (E : Env L P.toMainMap R X P.fold)
    (H : Head P p (headNs ns) (headK P p K)) (hfr : ∀ x ∈ permNames, x ∉ ns)
    (hp : PermWf R p) :
    Acc (qC L F) fs (GS L R X (headNs ns) (headK P p K) 0)
      (toACodeL (permTablesPC P p))
      (GS L R X (headNs ns) (headK P p K) p.kDelta) := by
  -- Strategy: five times `copyRuns_ok`; each table starts where the one before it ends.
  have hr : p.kDelta + 1 ≤ R.nst := hp.room
  have hkd : p.kDelta = 2 * p.n + p.m + p.m + (p.m - 1) := rfl
  obtain ⟨⟨-, hv, hg, hz⟩, ⟨hzn, hzl, -⟩, -⟩ := H.known
  have run : ∀ {pfx}, (pfx ++ "_i" ∈ permNames ∧ pfx ++ "_i" ∉ (permNames.take 11).reverse) →
      (pfx ++ "_dst_off" ∈ permNames ∧ pfx ++ "_dst_off" ∉ (permNames.take 11).reverse) →
      (pfx ++ "_src_off" ∈ permNames ∧ pfx ++ "_src_off" ∉ (permNames.take 11).reverse) →
      (pfx ++ "_dst_off" ≠ pfx ++ "_i" ∧ pfx ++ "_src_off" ≠ pfx ++ "_i" ∧
        pfx ++ "_src_off" ≠ pfx ++ "_dst_off") →
      (pfx ++ "_i" ≠ "vk" ∧ pfx ++ "_dst_off" ≠ "vk" ∧ pfx ++ "_src_off" ≠ "vk") →
      RunNames pfx (headNs ns) := fun a b c e v =>
    ⟨headNs_new hfr a, headNs_new hfr b, headNs_new hfr c, e, v⟩
  have table : ∀ {dst pfx k0} k1 (es : List CopyEntry), k0 + es.length = k1 →
      RunNames pfx (headNs ns) → (dst, BitVec.ofNat 256 (P.stack + 32 * k0)) ∈ headK P p K →
      (∀ w, some w ∈ es → DataAt R w.addr) → k1 ≤ R.nst →
      Acc (qC L F) fs (GS L R X (headNs ns) (headK P p K) k0)
        (toACodeL (copyRunsPC P.dataBase dst k0 pfx es.length 0 es))
        (GS L R X (headNs ns) (headK P p K) k1) := fun k1 es e hN hd hw hl => by
    subst e
    exact copyRuns_ok E H.toAround hN (H.keys _ hd).1 (H.keys _ hd).2 es.length 0 es
      (Nat.le_refl _) hw hl
  have e1 : p.kCur = p.n + p.n := Nat.two_mul _
  have e2 : p.kNext = p.kCur + p.m := rfl
  have e3 : p.kLast = p.kNext + p.m := rfl
  have hl : (p.zs.filterMap fun z => z.2.2.map some).length = p.m - 1 := by
    rw [← List.map_filterMap, List.length_map]; exact hp.last
  simp only [permTablesPC, toACodeL_append]
  refine Acc.append (Acc.append (Acc.append (Acc.append
    (table p.n p.vals (Nat.zero_add _) 
      (run (by decide) (by decide) (by decide) (by decide) (by decide)) hv hp.valsAt (by omega))
    (table p.kCur (p.sigmas.map some) (by rw [List.length_map, hp.sigmas]; exact e1.symm)
      (run (by decide) (by decide) (by decide) (by decide) (by decide)) hg
      (fun w hw => hp.sigmasAt w (by simpa using hw)) (by omega)))
    (table p.kNext (p.zs.map fun z => some z.1) (by rw [List.length_map]; rfl)
      (run (by decide) (by decide) (by decide) (by decide) (by decide))
      hz (fun w hw => ?_) (by omega)))
    (table p.kLast (p.zs.map fun z => some z.2.1) (by rw [List.length_map]; rfl)
      (run (by decide) (by decide) (by decide) (by decide) (by decide))
      hzn (fun w hw => ?_) (by omega)))
    (table p.kDelta (p.zs.filterMap fun z => z.2.2.map some) (by rw [hl]; rfl)
      (run (by decide) (by decide) (by decide) (by decide) (by decide))
      hzl (fun w hw => ?_) (by omega))
  · obtain ⟨z, h1, h2⟩ := List.mem_map.mp hw
    cases h2; exact (hp.zsAt z h1).1
  · obtain ⟨z, h1, h2⟩ := List.mem_map.mp hw
    cases h2; exact (hp.zsAt z h1).2.1
  · obtain ⟨z, h1, h2⟩ := List.mem_filterMap.mp hw
    obtain ⟨u, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4; exact (hp.zsAt z h1).2.2 _ h3

end

end Perm

/-- **The permutation body is accepted**, and keeps the state, for both ways to add the identities
    up.

    In words: in a scope `ns` that has the registers but none of the names of the body, the check
    accepts the body; after it the same names are in scope, the same values known, and the same
    slots meaningful as before: of the scratch, nothing is relied on.

    Hypotheses: `E`, the regions are where the memory map has them and the words that the body reads
    are written; `hN`, `hp`, the records are well formed; `hn`, with the weighted sum each of the
    `1 + 2 m` identities, for `m` sets, has a power in the table. -/
theorem perm_ok {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)}
    {ns : List String} {K : List (String × U256)} {P : NativePlan}
    (E : Env L P.toMainMap R X P.fold) (hS : Around P.fold ns K) (hfr : ∀ x ∈ permNames, x ∉ ns)
    (hN : NamedWf R P) {p : PermPlan} (hp : PermWf R p)
    (hn : Folding.Has P.fold (p.first + 1 + 2 * p.m)) :
    Acc (qC L F) fs (GS L R X ns K 0) (toACodeL (permBodyPC P p)) (GS L R X ns K 0) := by
  -- Strategy: the block's five parts in order; the constants' names, and the two names the
  -- identities leave in scope, are dropped at its end.
  rw [permBodyPC]
  split
  · exact Acc.nil (SLe.refl _ _)
  next hm0 =>
  have hr : p.kDelta + 1 ≤ R.nst := hp.room
  obtain ⟨H, hh⟩ := Perm.head_ok (F := F) (fs := fs) (d := 0) (P := P) (p := p) E hS hfr
  refine Acc.cons (Acc1.block_gs E hS (d' := p.kDelta + 1)
    (xs := "q_perm_zn" :: "q_perm_eval" :: (permNames.take 11).reverse) (K' := Perm.headK P p K) hr
    (Nat.zero_le _) (fun q hq => (H.keys q (List.mem_append_right _ hq)).2) ?_)
    (Acc.nil (SLe.refl _ _))
  simp only [toACodeL_append]
  exact Acc.append (Acc.append (Acc.append (Acc.append hh (Perm.tables_ok E H hfr hp))
    (Perm.boundary_ok E H hN (Nat.pos_of_ne_zero hm0) hn (Nat.le_refl _) (by omega)))
    (Perm.cont_ok E H hN hn (Nat.le_refl _) (by omega))) (Perm.sets_ok E H hN hp hn)

end Midfall.Proofs.Coverage.Qvm
