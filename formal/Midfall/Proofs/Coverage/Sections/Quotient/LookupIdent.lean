import Midfall.Proofs.Coverage.Sections.Quotient.LookupInputs

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.LookupIdent: the identities of a lookup

## Purpose
The three kinds of identities of a lookup argument (the boundary, one per chunk, the accumulator's
step), each a Yul block, are accepted by the check and keep the state. Layer: coverage (SPEC §3).

## Main definitions
* `Calls`: the optional helpers that some code calls are among those of the contract.

## Main statements
* `lkBoundary_ok`: identity 1.
* `lkChunk_ok`: **identity 2**, for a chunk with no input, one input, or more.
* `lkAcc_ok`: **identity 3**.

## Proof strategy
Each block computes the identity's value into `q_lookup_eval` and folds it (`evalFold_ok`). What
comes before are lines of the emitter (`lines_ok`), the table of the factors (`inputs_ok`) and the
products (`products_ok`).

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`lkBoundaryPC`, `lkChunkPC`, `lkAccPC`); Rust
`quotient.rs:1583-1748`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen.Quotient (callsL callsP)

/-- **The optional helpers that the code `c` calls are among `hs`.** -/
def Calls (hs : List PFn) (c : List PCode) : Prop :=
  ∀ f ∈ optHelpers, f.name ∈ callsL c → f ∈ hs

/-- The calls of two pieces of code. -/
theorem calls_append {hs : List PFn} {a b : List PCode} :
    Calls hs (a ++ b) ↔ Calls hs a ∧ Calls hs b := by
  simp only [Calls, callsL_append, List.mem_append]
  exact ⟨fun h => ⟨fun f hf hc => h f hf (.inl hc), fun f hf hc => h f hf (.inr hc)⟩,
    fun h f hf hc => hc.elim (h.1 f hf) (h.2 f hf)⟩

/-- The calls of a statement and of those after it. -/
theorem calls_cons {hs : List PFn} {a : PCode} {b : List PCode} :
    Calls hs (a :: b) ↔ Calls hs [a] ∧ Calls hs b := calls_append (a := [a])

/-- The calls of a block are those of its body. -/
theorem calls_block {hs : List PFn} {b : List PCode} : Calls hs [.block b] ↔ Calls hs b := by
  simp only [Calls, callsL, callsP, List.append_nil]

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState}
  {ns : List String} {K : List (String × U256)} {M : Nat} {hs : List PFn}
  {N : String → EvalWord → Prop} {P : NativePlan}

/-- **An identity's value and its fold**: for any accepted value `e`. -/
theorem evalFold_ok (h : Fit L cfg prog) (hm : MapFits cfg prog P.toMainMap) (hS : Around ns K)
    (hx : "q_lookup_eval" ∉ ns) {e : PExpr}
    (he : e.toAExpr.ok L (GS L cfg prog S0 ns K 0) = true) :
    Acc (qC L F) none (GS L cfg prog S0 ns K 0)
      (toACodeL (.letE "q_lookup_eval" e :: foldPC P "q_lookup_eval"))
      (GS L cfg prog S0 ("q_lookup_eval" :: ns) K 0) :=
  Acc.cons (Acc1.letE_new hS he hx (hS.free h hx))
    (mainFold_ok h hm (hS.cons _) (by simp [PExpr.toAExpr, AExpr.ok]))

/-- The evaluation in a data word can be read. -/
theorem evalWord_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    {w : EvalWord} (hw : DataAt cfg prog w.addr) :
    (w.loadPE P.dataBase).toAExpr.ok L (GS L cfg prog S0 ns K 0) = true := data_ok h hP hm hw

/-- **Identity 1 is accepted**: `(l_0 + l_last) · z`. -/
theorem lkBoundary_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (T : LkScope P.toMainMap M ns K) (hls : "q_lookup_lsum" ∈ ns) {l : LookupPlan}
    (hz : DataAt cfg prog l.z.addr) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K 0) (lkBoundaryPC P l).toACode
      (GS L cfg prog S0 ns K 0) := by
  have hS := T.tabs.around
  refine Acc1.block_gs h hS (xs := ["q_lookup_eval"]) (Nat.zero_le _) (Nat.le_refl 0)
    (fun p hp => (hS.keys p hp).2)
    (evalFold_ok h hm hS (T.fresh _ (by decide)) ?_)
  have := evalWord_ok (S0 := S0) (ns := ns) (K := K) h hP hm hz
  simp only [PExpr.toAExpr, AExpr.ok, this, decide_eq_true hls, decide_eq_true hS.hr,
    Bool.and_self]

/-- **Identity 2 is accepted**, for a chunk of any size up to `M` whose helper evaluation is `w`. -/
theorem lkChunk_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2) (T : LkScope P.toMainMap M ns K)
    (H : NamesFit cfg prog N) (hM : 3 * M ≤ cfg.nstack) {inputs : List (List NExpr)}
    (hk : inputs.length ≤ M) {w : EvalWord} (hw : DataAt cfg prog w.addr)
    (he : ∀ es ∈ inputs, ∀ e ∈ es, e.All fun k i rot w => N (colVar k i rot) w)
    (hc : Calls hs [lkChunkPC P M inputs w]) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K 0) (lkChunkPC P M inputs w).toACode
      (GS L cfg prog S0 ns K 0) := by
  -- Strategy: by the number of inputs; in each case a scope `xs ++ ns` in which the value can be
  -- computed, then `evalFold_ok`.
  have hS := T.tabs.around
  have hev : "q_lookup_eval" ∉ ns := T.fresh _ (by decide)
  match inputs, hk, he, hc with
  | [], _, _, _ =>
    exact Acc1.block_gs h hS (xs := ["q_lookup_eval"]) (Nat.zero_le _) (Nat.le_refl 0)
      (fun p hp => (hS.keys p hp).2) (evalFold_ok h hm hS hev rfl)
  | [f], _, he, hc =>
    have G := compress_wf H T.nostep P.pow5 T.theta f (NamesWf.empty ns) (acc := none) (by simp)
      fun e hm => eval_words P.pow5 (he f List.mem_cons_self e hm)
    simp only [lkChunkPC, calls_block] at hc ⊢
    set v := compress P.pow5 "q_lookup_theta" f none {}
    have hx : ∀ x ∈ (v.2.lines.map QStep.dst).reverse, stepName x = true :=
      fun x hx => G.next.wf.names x (List.mem_reverse.mp hx)
    have S1 := hS.append (v.2.lines.map QStep.dst).reverse
    rw [List.append_assoc] at hc ⊢
    refine Acc1.block_gs h hS (xs := "q_lookup_eval" :: (v.2.lines.map QStep.dst).reverse)
      (Nat.zero_le _) (Nat.le_refl 0) (fun p hp => (hS.keys p hp).2) ?_
    rw [toACodeL_append]
    refine Acc.append (lines_ok h hP hm hF hS (G.next.wf.calls (calls_append.mp hc).1))
      (evalFold_ok h hm S1 (T.fresh_append hx _ (by decide)) ?_)
    have h1 : v.1 ∈ (v.2.lines.map QStep.dst).reverse ++ ns := by
      rw [List.mem_append, List.mem_reverse]; exact G.live.symm
    have h2 := List.mem_append_right (v.2.lines.map QStep.dst).reverse T.beta
    have h3 := evalWord_ok (S0 := S0) (ns := (v.2.lines.map QStep.dst).reverse ++ ns) (K := K)
      h hP hm hw
    simp only [PExpr.toAExpr, AExpr.ok, h3, decide_eq_true h1, decide_eq_true h2,
      decide_eq_true S1.hr, Bool.and_self]
  | f :: g :: rest, hk, he, hc =>
    simp only [lkChunkPC, calls_block, List.append_assoc] at hc ⊢
    obtain ⟨xs, hx, A⟩ := inputs_ok (S0 := S0) h hP hm hF T H (by omega) he (calls_append.mp hc).1
    have S1 := (hS.append xs).cons "q_lookup_product" |>.cons "q_lookup_sum"
    refine Acc1.block_gs h hS (xs := "q_lookup_eval" :: "q_lookup_sum" :: "q_lookup_product" :: xs)
      (Nat.zero_le _) (Nat.le_refl 0) (fun p hp => (hS.keys p hp).2) ?_
    rw [toACodeL_append, toACodeL_append]
    refine Acc.append A (Acc.append (products_ok h hm (T.tabs.append xs) (T.fresh_append hx)
      (by simp) hk hM) (evalFold_ok h hm S1 ?_ ?_))
    · simpa using T.fresh_append hx "q_lookup_eval" (by decide)
    · have h3 := evalWord_ok (S0 := S0) (ns := "q_lookup_sum" :: "q_lookup_product" :: (xs ++ ns))
        (K := K) h hP hm hw
      have h4 := S1.hr
      simp only [PExpr.toAExpr, AExpr.ok, h3, decide_eq_true h4]
      simp

/-- **The end of identity 3**, once the sum of the helper evaluations can be read as `sumH`: the
    lines of the selector and of the compressed table, then the identity. `b` is the scope. -/
theorem lkAccTail_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2) (H : NamesFit cfg prog N)
    {b : List String} (hS : Around b K) (hth : "q_lookup_theta" ∈ b) (hbt : "q_lookup_beta" ∈ b)
    (hac : "q_lookup_active" ∈ b) (hno : ∀ x ∈ b, stepName x = false)
    (hf : ∀ x ∈ ["q_lookup_s_sum_h", "q_lookup_diff", "q_lookup_t_beta", "q_lookup_core",
      "q_lookup_eval"], x ∉ b) {sumH : PExpr}
    (hsum : ∀ xs, sumH.toAExpr.ok L (GS L cfg prog S0 (xs ++ b) K 0) = true) {l : LookupPlan}
    (hl : DataAt cfg prog l.m.addr ∧ DataAt cfg prog l.z.addr ∧ DataAt cfg prog l.zNext.addr)
    (he : ∀ e ∈ l.selector :: l.table, e.All fun k i rot w => N (colVar k i rot) w)
    {n1 : String × Names} (hn1 : n1 = (l.selector.eval P.pow5).emit {}) {n2 : String × Names}
    (hn2 : n2 = compress P.pow5 "q_lookup_theta" l.table none n1.2) (hc : Calls hs (n2.2.code P)) :
    ∃ xs, Acc (qC L F) none (GS L cfg prog S0 b K 0)
      (toACodeL (n2.2.code P ++
        [.letE "q_lookup_s_sum_h" (pmulmod (pv n1.1) sumH (pv "r")),
         .letE "q_lookup_diff" (.op3 .addmod (l.zNext.loadPE P.dataBase) (.op2 .sub (pv "r")
           (.op3 .addmod (l.z.loadPE P.dataBase) (pv "q_lookup_s_sum_h") (pv "r"))) (pv "r")),
         .letE "q_lookup_t_beta" (.op3 .addmod (pv n2.1) (pv "q_lookup_beta") (pv "r")),
         .letE "q_lookup_core" (.op3 .addmod
           (pmulmod (pv "q_lookup_diff") (pv "q_lookup_t_beta") (pv "r"))
           (l.m.loadPE P.dataBase) (pv "r")),
         .letE "q_lookup_eval" (pmulmod (pv "q_lookup_active") (pv "q_lookup_core") (pv "r"))] ++
        foldPC P "q_lookup_eval")) (GS L cfg prog S0 (xs ++ b) K 0) := by
  -- Strategy: the lines, all from one run of the emitter; then five declarations of new names, the
  -- last with the fold.
  have G1 : Gave cfg prog N b {} n1 := hn1 ▸ emit_wf H hno _ (NamesWf.empty b)
    (eval_words P.pow5 (he _ List.mem_cons_self))
  have G2 : Gave cfg prog N b n1.2 n2 := hn2 ▸ compress_wf H hno P.pow5 hth l.table G1.next
    (acc := none) (by simp) fun e hm => eval_words P.pow5 (he e (List.mem_cons_of_mem _ hm))
  have m1 := G2.keep G1.live
  have m2 := G2.live
  have hstep := G2.next.wf.names
  have A := lines_ok (S0 := S0) (d := 0) h hP hm hF hS (G2.next.wf.calls hc)
  set ys := (n2.2.lines.map QStep.dst).reverse with hys
  have hy : ∀ x ∈ ["q_lookup_s_sum_h", "q_lookup_diff", "q_lookup_t_beta", "q_lookup_core",
      "q_lookup_eval"], x ∉ ys ++ b := by
    intro x hx hc
    rcases List.mem_append.mp hc with hc | hc
    · have h1 := hstep x (List.mem_reverse.mp (hys ▸ hc))
      have h2 : ∀ y ∈ ["q_lookup_s_sum_h", "q_lookup_diff", "q_lookup_t_beta", "q_lookup_core",
        "q_lookup_eval"], stepName y = false := by decide
      rw [h2 x hx] at h1; cases h1
    · exact hf x hx hc
  have m1' : n1.1 ∈ ys ++ b := by rw [List.mem_append, hys, List.mem_reverse]; exact m1.symm
  have m2' : n2.1 ∈ ys ++ b := by rw [List.mem_append, hys, List.mem_reverse]; exact m2.symm
  have S1 := hS.append ys
  have S2 := S1.cons "q_lookup_s_sum_h"
  have S3 := S2.cons "q_lookup_diff"
  have S4 := S3.cons "q_lookup_t_beta"
  have S5 := S4.cons "q_lookup_core"
  have x1 := hy "q_lookup_s_sum_h" (by decide)
  have x2 : "q_lookup_diff" ∉ "q_lookup_s_sum_h" :: (ys ++ b) := by
    simpa using hy "q_lookup_diff" (by decide)
  have x3 : "q_lookup_t_beta" ∉ "q_lookup_diff" :: "q_lookup_s_sum_h" :: (ys ++ b) := by
    simpa using hy "q_lookup_t_beta" (by decide)
  have x4 : "q_lookup_core" ∉ "q_lookup_t_beta" :: "q_lookup_diff" :: "q_lookup_s_sum_h" ::
      (ys ++ b) := by simpa using hy "q_lookup_core" (by decide)
  have x5 : "q_lookup_eval" ∉ "q_lookup_core" :: "q_lookup_t_beta" :: "q_lookup_diff" ::
      "q_lookup_s_sum_h" :: (ys ++ b) := by simpa using hy "q_lookup_eval" (by decide)
  have hr := S1.hr
  have hbt' := List.mem_append_right ys hbt
  have hac' := List.mem_append_right ys hac
  refine ⟨"q_lookup_eval" :: "q_lookup_core" :: "q_lookup_t_beta" :: "q_lookup_diff" ::
    "q_lookup_s_sum_h" :: ys, ?_⟩
  rw [List.append_assoc, toACodeL_append]
  refine Acc.append A ?_
  refine Acc.cons (Acc1.letE_new S1 ?_ x1 (S1.free h x1)) ?_
  · simp only [PExpr.toAExpr, AExpr.ok, hsum ys, decide_eq_true m1', decide_eq_true hr,
      Bool.and_self]
  refine Acc.cons (Acc1.letE_new S2 ?_ x2 (S2.free h x2)) ?_
  · have h1 := evalWord_ok (S0 := S0) (ns := "q_lookup_s_sum_h" :: (ys ++ b)) (K := K)
      h hP hm hl.2.1
    have h2 := evalWord_ok (S0 := S0) (ns := "q_lookup_s_sum_h" :: (ys ++ b)) (K := K)
      h hP hm hl.2.2
    simp only [PExpr.toAExpr, AExpr.ok, h1, h2, decide_eq_true S2.hr]
    simp
  refine Acc.cons (Acc1.letE_new S3 ?_ x3 (S3.free h x3)) ?_
  · simp only [PExpr.toAExpr, AExpr.ok, List.mem_cons, m2', hbt', hr, or_true, decide_true,
      Bool.and_self]
  refine Acc.cons (Acc1.letE_new S4 ?_ x4 (S4.free h x4)) ?_
  · have h1 := evalWord_ok (S0 := S0) (ns := "q_lookup_t_beta" :: "q_lookup_diff" ::
      "q_lookup_s_sum_h" :: (ys ++ b)) (K := K) h hP hm hl.1
    simp only [PExpr.toAExpr, AExpr.ok, h1, decide_eq_true S4.hr]
    simp
  exact evalFold_ok h hm S5 x5 (by
    simp only [PExpr.toAExpr, AExpr.ok, List.mem_cons, hac', hr, or_true, true_or, decide_true,
      Bool.and_self])

/-- The sum of the helper evaluations is accepted: one declaration, then one addition for each
    evaluation after the first. -/
theorem sumH_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hS : Around ns K) (hx : "q_lookup_sum_h" ∉ ns) {w : EvalWord} {ws : List EvalWord}
    (hw : ∀ v ∈ w :: ws, DataAt cfg prog v.addr) :
    Acc (qC L F) none (GS L cfg prog S0 ns K 0)
      (toACodeL (.letE "q_lookup_sum_h" (w.loadPE P.dataBase) :: ws.map fun v =>
        .assign "q_lookup_sum_h" (.op3 .addmod (pv "q_lookup_sum_h") (v.loadPE P.dataBase)
          (pv "r")))) (GS L cfg prog S0 ("q_lookup_sum_h" :: ns) K 0) := by
  refine Acc.cons (Acc1.letE_new hS (evalWord_ok h hP hm (hw w List.mem_cons_self)) hx
    (hS.free h hx)) ?_
  have hw' := fun v hv => hw v (List.mem_cons_of_mem _ hv)
  clear hw
  induction ws with
  | nil => exact Acc.nil (SLe.refl _ _)
  | cons v ws ih =>
    refine Acc.cons (Acc1.assign_keep ?_ List.mem_cons_self (hS.look_none hx) (hS.free h hx))
      (ih fun u hu => hw' u (List.mem_cons_of_mem _ hu))
    have := evalWord_ok (S0 := S0) (ns := "q_lookup_sum_h" :: ns) (K := K) h hP hm
      (hw' v List.mem_cons_self)
    simp [PExpr.toAExpr, AExpr.ok, this, hS.hr]

/-- **Identity 3 is accepted**: the accumulator's step. -/
theorem lkAcc_ok (h : Fit L cfg prog) (hP : QPre L cfg S0) (hm : MapFits cfg prog P.toMainMap)
    (hF : ∀ f ∈ hs, F.lookup f.name = some (PFn.sig f).2) (T : LkScope P.toMainMap M ns K)
    (hac : "q_lookup_active" ∈ ns) (H : NamesFit cfg prog N) {l : LookupPlan}
    (hl : DataAt cfg prog l.m.addr ∧ DataAt cfg prog l.z.addr ∧ DataAt cfg prog l.zNext.addr ∧
      ∀ w ∈ l.hs, DataAt cfg prog w.addr)
    (he : ∀ e ∈ l.selector :: l.table, e.All fun k i rot w => N (colVar k i rot) w)
    (hc : Calls hs [lkAccPC P l]) :
    Acc1 (qC L F) none (GS L cfg prog S0 ns K 0) (lkAccPC P l).toACode
      (GS L cfg prog S0 ns K 0) := by
  -- Strategy: with and without helper evaluations; `lkAccTail_ok` from the scope after the sum.
  have hS := T.tabs.around
  obtain ⟨m, hv, z, zn, chunks, table, sel⟩ := l
  have ht := (⟨hl.1, hl.2.1, hl.2.2.1⟩ : _ ∧ _ ∧ _)
  cases hv with
  | nil =>
    simp only [lkAccPC, calls_block, List.nil_append] at hc ⊢
    obtain ⟨xs, A⟩ := lkAccTail_ok (S0 := S0) h hP hm hF H hS T.theta T.beta hac T.nostep
      (fun x hx => T.fresh x ((by decide : ∀ y ∈ ["q_lookup_s_sum_h", "q_lookup_diff",
        "q_lookup_t_beta", "q_lookup_core", "q_lookup_eval"], y ∈ lkLocal) x hx))
      (sumH := pd 0) (fun _ => rfl) ht he rfl rfl (calls_append.mp (calls_append.mp hc).1).1
    exact Acc1.block_gs h hS (xs := xs) (Nat.zero_le _) (Nat.le_refl 0)
      (fun p hp => (hS.keys p hp).2) A
  | cons w ws =>
    have hx := T.fresh "q_lookup_sum_h" (by decide)
    simp only [lkAccPC, calls_block] at hc ⊢
    rw [List.append_assoc, List.append_assoc] at hc ⊢
    obtain ⟨xs, A⟩ := lkAccTail_ok (S0 := S0) h hP hm hF H (hS.cons "q_lookup_sum_h")
      (List.mem_cons_of_mem _ T.theta) (List.mem_cons_of_mem _ T.beta)
      (List.mem_cons_of_mem _ hac)
      (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ by decide) (T.nostep x))
      (fun x hx hc => (List.mem_cons.mp hc).elim
        (fun e => absurd (e ▸ hx) (by decide))
        (T.fresh x ((by decide : ∀ y ∈ ["q_lookup_s_sum_h", "q_lookup_diff",
          "q_lookup_t_beta", "q_lookup_core", "q_lookup_eval"], y ∈ lkLocal) x hx)))
      (sumH := pv "q_lookup_sum_h") (fun _ => by simp [PExpr.toAExpr, AExpr.ok]) ht he rfl rfl
      (calls_append.mp (calls_append.mp hc).2).1
    refine Acc1.block_gs h hS (xs := xs ++ ["q_lookup_sum_h"]) (Nat.zero_le _) (Nat.le_refl 0)
      (fun p hp => (hS.keys p hp).2) ?_
    rw [toACodeL_append, List.append_assoc]
    refine Acc.append (sumH_ok h hP hm hS hx hl.2.2.2) ?_
    rw [List.append_assoc] at A
    exact A

end

end Midfall.Proofs.Coverage.Qvm
