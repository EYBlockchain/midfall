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
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {M : Nat} {hs : List PFn}
  {N : String → EvalWord → Prop} {P : NativePlan}

/-- **The identities of one lookup are accepted**, in one block. -/
theorem lookupPC_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2) (T : LkScope P.toMainMap M ns K)
    (hac : "q_lookup_active" ∈ ns) (hls : "q_lookup_lsum" ∈ ns) (H : NamesFit cfg prog N)
    (hM : 3 * M ≤ cfg.nstack) {l : LookupPlan} (hk : ∀ c ∈ l.chunks, c.length ≤ M)
    (hl : DataAt cfg prog l.m.addr ∧ DataAt cfg prog l.z.addr ∧ DataAt cfg prog l.zNext.addr ∧
      ∀ w ∈ l.hs, DataAt cfg prog w.addr)
    (he : ∀ e ∈ l.selector :: (l.table ++ l.chunks.flatten.flatten),
      e.All fun k i rot w => N (colVar k i rot) w) (hc : Calls hs [lookupPC P M l]) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K 0) (lookupPC P M l).toACode
      (GS L cfg prog S0 ns K 0) := by
  have hS := T.tabs.around
  rw [lookupPC, List.cons_append, calls_block, calls_cons, calls_append] at hc
  refine Acc1.block_gs h hS (xs := []) (Nat.zero_le _) (Nat.le_refl 0)
    (fun p hp => (hS.keys p hp).2) ?_
  rw [List.cons_append]
  refine Acc.cons (lkBoundary_ok h hP hm T hls hl.2.1) ?_
  rw [toACodeL_append]
  refine Acc.append ?_ (Acc.cons (lkAcc_ok h hP hm hF T hac H hl (fun e hm' => he e ?_) hc.2.2)
    (Acc.nil (SLe.refl _ _)))
  · have hz : ∀ c ∈ l.chunks.zip l.hs, c.1 ∈ l.chunks ∧ DataAt cfg prog c.2.addr :=
      fun c hc => ⟨(List.of_mem_zip hc).1, hl.2.2.2 _ (List.of_mem_zip hc).2⟩
    have hc' := hc.2.1
    clear hc
    generalize l.chunks.zip l.hs = cs at hz hc'
    induction cs with
    | nil => exact Acc.nil (SLe.refl _ _)
    | cons c cs ih =>
      rw [List.map_cons, calls_cons] at hc'
      obtain ⟨h1, h2⟩ := hz c List.mem_cons_self
      exact Acc.cons (lkChunk_ok h hP hm hF T H hM (hk _ h1) h2
        (fun es hes e hee => he e (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatten.mpr ⟨es, List.mem_flatten.mpr ⟨_, h1, hes⟩, hee⟩)))) hc'.1)
        (ih (fun d hd => hz d (List.mem_cons_of_mem _ hd)) hc'.2)
  · rcases List.mem_cons.mp hm' with rfl | hm'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hm')

/-- **The head of the body is accepted**: after it the scope has the ten names of `lkHead`, and the
    addresses of the three tables are known. -/
theorem lookupHead_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hS : Around ns K) (hfr : ∀ x ∈ lookupNames, x ∉ ns) (hN : NamedWf cfg prog P) :
    ∃ K', Tabs P.toMainMap M (lkHead ++ ns) K' ∧ (∀ p ∈ K, look K' p.1 = some p.2) ∧
      Acc (qC L F) none (GS L cfg prog S0 ns K 0) (toACodeL (lookupHeadPC P M))
        (GS L cfg prog S0 (lkHead ++ ns) K' 0) := by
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
  have fr : ∀ {b : List String} {x : String}, "vk" ∈ b → x ∉ b → L.varFree x = true :=
    fun hv hx => h.varFree fun e => hx (e ▸ hv)
  refine Acc.cons (Acc1.letE_known rfl rfl n1 (fr hS.hvk n1)) ?_
  refine Acc.cons (Acc1.letE_known rfl rfl n2 (fr S1.hvk n2)) ?_
  refine Acc.cons (Acc1.letE_known rfl rfl n3 (fr S2.hvk n3)) ?_
  refine Acc.cons (Acc1.letE_new S3 (data_ok h hP hm hN.l0)
    (by simpa using hfr "q_lookup_l0" (by decide)) (h.varFree (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S4 (data_ok h hP hm hN.lLast)
    (by simpa using hfr "q_lookup_llast" (by decide)) (h.varFree (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S5 (data_ok h hP hm hN.lBlind)
    (by simpa using hfr "q_lookup_lblind" (by decide)) (h.varFree (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S6 (by simp [PExpr.toAExpr, AExpr.ok, hS.hr])
    (by simpa using hfr "q_lookup_lsum" (by decide)) (h.varFree (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S7 (by simp [PExpr.toAExpr, AExpr.ok, hS.hr])
    (by simpa using hfr "q_lookup_active" (by decide)) (h.varFree (by decide))) ?_
  refine Acc.cons (Acc1.letE_new S8 (data_ok h hP hm hN.beta)
    (by simpa using hfr "q_lookup_beta" (by decide)) (h.varFree (by decide))) ?_
  exact Acc.cons (Acc1.letE_new S9 (data_ok h hP hm hN.theta)
    (by simpa using hfr "q_lookup_theta" (by decide)) (h.varFree (by decide)))
    (Acc.nil (SLe.refl _ _))

/-- **The lookup body is accepted**, and keeps the state.

    In words: in a scope `ns` that has the registers but none of the names of the body, with the
    interpreter's memory and an empty stack, the check accepts the body of the lookups `ls`; after
    it the same names are in scope, the same values known, the same slots meaningful.

    Hypotheses: `h`, `hm`, the regions are where the interpreter and the memory map have them; `hP`,
    the data words are meaningful; `hN`, `hl`, the records are well formed; `hF`, `hc`, the helpers
    that the lines call are functions of the contract. -/
theorem lookup_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hS : Around ns K) (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2)
    (hno : ∀ x ∈ ns, stepName x = false) (hfr : ∀ x ∈ lookupNames, x ∉ ns)
    (hN : NamedWf cfg prog P) {ls : List LookupPlan} (hl : LookupsWf cfg prog ls)
    (hc : ∀ f ∈ optHelpers, f.name ∈ Midfall.Gen.Quotient.callsL (lookupBodyPC P ls) → f ∈ hs) :
    Acc (qC L F) none (GS L cfg prog S0 ns K 0) (toACodeL (lookupBodyPC P ls))
      (GS L cfg prog S0 ns K 0) := by
  obtain ⟨N, H, he⟩ := hl.exprs
  have hM : 3 * maxParallel ls ≤ cfg.nstack := hl.room
  obtain ⟨K', T, hK, A⟩ := lookupHead_ok (F := F) (M := maxParallel ls) h hP hm hS hfr hN
  have hd : ∀ x ∈ lkHead, stepName x = false := by decide
  have hh : ∀ x ∈ lkLocal, x ∉ lkHead ∧ x ∈ lookupNames := by decide
  have T' : LkScope P.toMainMap (maxParallel ls) (lkHead ++ ns) K' :=
    ⟨T, List.mem_append_left _ (by decide), List.mem_append_left _ (by decide),
      fun x hx => (List.mem_append.mp hx).elim (hd x) (hno x),
      fun x hx hc => (List.mem_append.mp hc).elim (hh x hx).1 (hfr x (hh x hx).2)⟩
  unfold lookupBodyPC at hc ⊢
  split
  · exact Acc.nil (SLe.refl _ _)
  · next hne =>
    rw [ite_eq_right hne] at hc
    have hc' := (calls_append.mp (calls_block.mp hc)).2
    refine Acc.cons (Acc1.block_gs h hS (xs := lkHead) (Nat.zero_le _) (Nat.le_refl 0) hK ?_)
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
      exact Acc.cons (lookupPC_ok h hP hm hF T' (List.mem_append_left _ (by decide))
        (List.mem_append_left _ (by decide)) H hM (hk l List.mem_cons_self)
        (hev l List.mem_cons_self) (he l List.mem_cons_self) hc'.1)
        (ih (fun u hu => he u (List.mem_cons_of_mem _ hu))
          (fun u hu => hev u (List.mem_cons_of_mem _ hu)) hc'.2
          fun u hu => hk u (List.mem_cons_of_mem _ hu))

end

end Midfall.Proofs.Coverage.Qvm
