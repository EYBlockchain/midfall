import Midfall.Proofs.Coverage.Sections.Quotient.LookupIdent

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Lookup: the lookup body is accepted

## Purpose
The native body of all lookup arguments is accepted by the check, for any number of lookups, of
chunks and of inputs, and keeps the state of the interpreter's loop around it. Layer: coverage
(SPEC §3).

## Main definitions
* `lookupNames`: the names the body declares.

## Main statements
* `lookup_ok`: **the lookup body is accepted.**

## Proof strategy
The head declares ten names over the surrounding scope, three of them with known values: that is an
`LkScope`. Each identity of each lookup keeps the state there (`lkBoundary_ok`, `lkChunk_ok`,
`lkAcc_ok`). A chunk has at most `maxParallel` inputs, so the tables have room.

## Assumptions
`LookupsWf` and `NamedWf`, which hold for every plan (`Sections/Quotient`, the files on the plan).

## Not covered
The values that the body computes: only that the check accepts it.

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean`; Rust `quotient.rs:1542-1755`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-- The names of the head of the lookup body, innermost first. -/
def lkHead : List String :=
  ["q_lookup_theta", "q_lookup_beta", "q_lookup_active", "q_lookup_lsum", "q_lookup_lblind",
   "q_lookup_llast", "q_lookup_l0", "q_lookup_suffix", "q_lookup_prefix", "q_lookup_f"]

/-- **The names that the lookup body declares**, but for those of the emitter's lines. -/
def lookupNames : List String :=
  ["q_lookup_f", "q_lookup_prefix", "q_lookup_suffix", "q_lookup_l0", "q_lookup_llast",
   "q_lookup_lblind", "q_lookup_lsum", "q_lookup_active", "q_lookup_beta", "q_lookup_theta",
   "q_lookup_shared_i", "q_lookup_shared_off", "q_lookup_shared_tail",
   "q_lookup_shared_compressed", "q_lookup_product", "q_lookup_prod_i", "q_lookup_pref_i",
   "q_lookup_pref_prev", "q_lookup_suf_i", "q_lookup_suf_prev", "q_lookup_sum",
   "q_lookup_sum_i", "q_lookup_eval", "q_lookup_sum_h", "q_lookup_s_sum_h", "q_lookup_diff",
   "q_lookup_t_beta", "q_lookup_core"]

/-- **No chunk has more inputs than `maxParallel`.** -/
theorem le_maxParallel {ls : List LookupPlan} {l : LookupPlan} (hl : l ∈ ls)
    {c : List (List NExpr)} (hc : c ∈ l.chunks) : c.length ≤ maxParallel ls := by
  have hm : c.length ∈ ls.flatMap fun l => l.chunks.map List.length :=
    List.mem_flatMap.mpr ⟨l, hl, List.mem_map_of_mem hc⟩
  unfold maxParallel
  split
  · next e => rw [e] at hm; cases hm
  · next k ks e =>
    rw [e] at hm
    rcases List.mem_cons.mp hm with h | h
    · rw [h]; exact (le_foldl_max ks k).1
    · exact (le_foldl_max ks k).2 _ h

section
variable {L : Layout} {R : Room} {X : DSet} {F : Fns} {fs : Option (List String)}
  {ns : List String} {K : List (String × U256)} {M : Nat}
  {N : String → EvalWord → Prop} {P : NativePlan}

/-- **The identities of one lookup are accepted**, in one block. -/
theorem lookupPC_ok (E : Env L P.toMainMap R X P.fold) (T : LkScope P.fold P.toMainMap M ns K)
    (hac : "q_lookup_active" ∈ ns) (hls : "q_lookup_lsum" ∈ ns) (H : NamesFit R N)
    (hM : 3 * M ≤ R.nst) {l : LookupPlan} (hk : ∀ c ∈ l.chunks, c.length ≤ M)
    (hl : DataAt R l.m.addr ∧ DataAt R l.z.addr ∧ DataAt R l.zNext.addr ∧
      ∀ w ∈ l.hs, DataAt R w.addr)
    (he : ∀ e ∈ l.selector :: (l.table ++ l.chunks.flatten.flatten),
      e.All fun k i rot w => N (colVar k i rot) w)
    (hn : Folding.Has P.fold (l.first + 2 + (l.chunks.zip l.hs).length))
    (hc : Calls5 F P.toMainMap P.fold [lookupPC P M l]) :
    Acc1 (qC L F) fs (GS L R X ns K 0) (lookupPC P M l).toACode (GS L R X ns K 0) := by
  -- Strategy: the three kinds of identities; the chunks by induction, with the number of the first
  -- chunk's identity as a parameter.
  have hS := T.tabs.around
  rw [lookupPC, List.cons_append, calls_block, calls_cons, calls_append] at hc
  refine Acc1.block_gs E hS (xs := []) (Nat.zero_le _) (Nat.le_refl 0)
    (fun p hp => (hS.keys p hp).2) ?_
  rw [List.cons_append]
  refine Acc.cons (lkBoundary_ok E T hls hl.2.1 (hn.le (by omega))) ?_
  rw [toACodeL_append]
  refine Acc.append ?_ (Acc.cons (lkAcc_ok E T hac H hl (fun e hm' => he e ?_)
    (hn.le (by omega)) hc.2.2)
    (Acc.nil (SLe.refl _ _)))
  · have hz : ∀ c ∈ l.chunks.zip l.hs, c.1 ∈ l.chunks ∧ DataAt R c.2.addr :=
      fun c hc => ⟨(List.of_mem_zip hc).1, hl.2.2.2 _ (List.of_mem_zip hc).2⟩
    have hc' := hc.2.1
    have go : ∀ (cs : List (List (List NExpr) × EvalWord)) (k : Nat),
        k + cs.length ≤ (l.chunks.zip l.hs).length →
        (∀ c ∈ cs, c.1 ∈ l.chunks ∧ DataAt R c.2.addr) →
        Calls5 F P.toMainMap P.fold ((cs.zipIdx k).map
          (fun c => lkChunkPC P M c.1.1 c.1.2 (l.first + 1 + c.2))) →
        Acc (qC L F) fs (GS L R X ns K 0) (toACodeL ((cs.zipIdx k).map
          (fun c => lkChunkPC P M c.1.1 c.1.2 (l.first + 1 + c.2)))) (GS L R X ns K 0) := by
      intro cs
      induction cs with
      | nil => exact fun _ _ _ _ => Acc.nil (SLe.refl _ _)
      | cons c cs ih =>
        intro k hk' hz' hc''
        rw [List.length_cons] at hk'
        rw [List.zipIdx_cons, List.map_cons] at hc'' ⊢
        rw [calls_cons] at hc''
        obtain ⟨h1, h2⟩ := hz' c List.mem_cons_self
        exact Acc.cons (lkChunk_ok E T H hM (hk _ h1) h2
          (fun es hes e hee => he e (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatten.mpr ⟨es, List.mem_flatten.mpr ⟨_, h1, hes⟩, hee⟩))))
          (hn.le (by simp only; omega)) hc''.1)
          (ih (k + 1) (by omega) (fun d hd => hz' d (List.mem_cons_of_mem _ hd)) hc''.2)
    exact go _ 0 (by omega) hz hc'
  · rcases List.mem_cons.mp hm' with rfl | hm'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm')

/-- **The head of the body is accepted**: after it the scope has the ten names of `lkHead`, and the
    addresses of the three tables are known. -/
theorem lookupHead_ok (E : Env L P.toMainMap R X P.fold)
    (hS : Around P.fold ns K) (hfr : ∀ x ∈ lookupNames, x ∉ ns) (hN : NamedWf R P) :
    ∃ K', Tabs P.fold P.toMainMap M (lkHead ++ ns) K' ∧ (∀ p ∈ K, look K' p.1 = some p.2) ∧
      Acc (qC L F) fs (GS L R X ns K 0) (toACodeL (lookupHeadPC P M))
        (GS L R X (lkHead ++ ns) K' 0) := by
  -- Strategy: ten declarations, the first three known; each name is new because it is none of the
  -- names before it.
  have n1 := hfr "q_lookup_f" (by decide)
  have S1 := hS.known n1 (BitVec.ofNat 256 (P.stack + 32 * 0))
  have n2 : "q_lookup_prefix" ∉ "q_lookup_f" :: ns := by
    simpa using hfr "q_lookup_prefix" (by decide)
  have S2 := S1.known n2 (BitVec.ofNat 256 (P.stack + 32 * M))
  have n3 : "q_lookup_suffix" ∉ "q_lookup_prefix" :: "q_lookup_f" :: ns := by
    simpa using hfr "q_lookup_suffix" (by decide)
  have S3 := S2.known n3 (BitVec.ofNat 256 (P.stack + 32 * (2 * M)))
  have S4 := S3.cons "q_lookup_l0"
  have S5 := S4.cons "q_lookup_llast"
  have S6 := S5.cons "q_lookup_lblind"
  have S7 := S6.cons "q_lookup_lsum"
  have S8 := S7.cons "q_lookup_active"
  have S9 := S8.cons "q_lookup_beta"
  have S10 := S9.cons "q_lookup_theta"
  refine ⟨_, ⟨S10, look_skip (by decide) (look_skip (by decide) (look_head _ _)),
    look_skip (by decide) (look_head _ _), look_head _ _⟩, fun p hp => ?_, ?_⟩
  · have hp1 := (hS.keys p hp).1
    exact look_skip (fun e => hfr _ (by decide) (e ▸ hp1)) (look_skip
      (fun e => hfr _ (by decide) (e ▸ hp1)) (look_skip (fun e => hfr _ (by decide) (e ▸ hp1))
        (hS.keys p hp).2))
  refine Acc.cons (Acc1.letE_known rfl rfl n1 (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_known rfl rfl n2 (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_known rfl rfl n3 (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S3 (data_ok E hN.l0 (Nat.zero_le _))
    (by simpa using hfr "q_lookup_l0" (by decide)) (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S4 (data_ok E hN.lLast (Nat.zero_le _))
    (by simpa using hfr "q_lookup_llast" (by decide)) (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S5 (data_ok E hN.lBlind (Nat.zero_le _))
    (by simpa using hfr "q_lookup_lblind" (by decide)) (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S6 (by simp [PExpr.toAExpr, AExpr.ok, hS.hr])
    (by simpa using hfr "q_lookup_lsum" (by decide)) (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S7 (by simp [PExpr.toAExpr, AExpr.ok, hS.hr])
    (by simpa using hfr "q_lookup_active" (by decide)) (E.free (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S8 (data_ok E hN.beta (Nat.zero_le _))
    (by simpa using hfr "q_lookup_beta" (by decide)) (E.free (by decide))) ?_
  exact Acc.cons (Acc1.letE_new S9 (data_ok E hN.theta (Nat.zero_le _))
    (by simpa using hfr "q_lookup_theta" (by decide)) (E.free (by decide)))
    (Acc.nil (SLe.refl _ _))

/-- **The lookup body is accepted**, and keeps the state, for both ways to add the identities up.

    In words: in a scope `ns` that has the registers but none of the names of the body, the check
    accepts the body of the lookups `ls`; after it the same names are in scope, the same values
    known, and the same slots meaningful as before: of the scratch, nothing is relied on.

    Hypotheses: `E`, the regions are where the memory map has them and the words that the body reads
    are written; `hN`, `hl`, the records are well formed; `hn`, with the weighted sum every identity
    has a power in the table; `hc`, `q_pow5` is a function of the contract if the lines call it. -/
theorem lookup_ok (E : Env L P.toMainMap R X P.fold) (hS : Around P.fold ns K)
    (hno : ∀ x ∈ ns, stepName x = false) (hfr : ∀ x ∈ lookupNames, x ∉ ns)
    (hN : NamedWf R P) {ls : List LookupPlan} (hl : LookupsWf R ls)
    (hn : ∀ l ∈ ls, Folding.Has P.fold (l.first + 2 + (l.chunks.zip l.hs).length))
    (hc : Calls5 F P.toMainMap P.fold (lookupBodyPC P ls)) :
    Acc (qC L F) fs (GS L R X ns K 0) (toACodeL (lookupBodyPC P ls)) (GS L R X ns K 0) := by
  -- Strategy: the head gives the names of the tables (`lookupHead_ok`); in their scope the lookups
  -- are accepted one after the other. Without lookups there is no line.
  obtain ⟨N, H, he⟩ := hl.exprs
  have hM : 3 * maxParallel ls ≤ R.nst := hl.room
  obtain ⟨K', T, hK, A⟩ := lookupHead_ok (F := F) (fs := fs) (M := maxParallel ls) E hS hfr hN
  have hd : ∀ x ∈ lkHead, stepName x = false := by decide
  have hh : ∀ x ∈ lkLocal, x ∉ lkHead ∧ x ∈ lookupNames := by decide
  have T' : LkScope P.fold P.toMainMap (maxParallel ls) (lkHead ++ ns) K' :=
    ⟨T, List.mem_append_left _ (by decide), List.mem_append_left _ (by decide),
      fun x hx => (List.mem_append.mp hx).elim (hd x) (hno x),
      fun x hx hc => (List.mem_append.mp hc).elim (hh x hx).1 (hfr x (hh x hx).2)⟩
  unfold lookupBodyPC at hc ⊢
  split
  · exact Acc.nil (SLe.refl _ _)
  · next hne =>
    rw [ite_eq_right hne] at hc
    have hc' := (calls_append.mp (calls_block.mp hc)).2
    refine Acc.cons (Acc1.block_gs E hS (xs := lkHead) (Nat.zero_le _) (Nat.le_refl 0) hK ?_)
      (Acc.nil (SLe.refl _ _))
    rw [toACodeL_append]
    refine Acc.append A ?_
    have hk : ∀ l ∈ ls, ∀ c ∈ l.chunks, c.length ≤ maxParallel ls := fun l hl c hc =>
      le_maxParallel hl hc
    have hev := hl.evals
    clear hc hne hl A
    generalize maxParallel ls = M at *
    induction ls with
    | nil => exact Acc.nil (SLe.refl _ _)
    | cons l ls ih =>
      rw [List.map_cons, calls_cons] at hc'
      exact Acc.cons (lookupPC_ok E T' (List.mem_append_left _ (by decide))
        (List.mem_append_left _ (by decide)) H hM (hk l List.mem_cons_self)
        (hev l List.mem_cons_self) (he l List.mem_cons_self)
        (hn l List.mem_cons_self) hc'.1)
        (ih (fun u hu => hn u (List.mem_cons_of_mem _ hu))
          (fun u hu => he u (List.mem_cons_of_mem _ hu))
          (fun u hu => hev u (List.mem_cons_of_mem _ hu)) hc'.2
          fun u hu => hk u (List.mem_cons_of_mem _ hu))

end

end Midfall.Proofs.Coverage.Qvm
