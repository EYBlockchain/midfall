import Midfall.Proofs.Coverage.Text.Direct.Tree
import Midfall.Proofs.Quotient.Direct.Neighbours

/-!
# Midfall.Proofs.Coverage.Text.Direct.Section: the direct quotient can be printed

## Purpose
Puts the parts of the text proof together: the functions of the gate identities, the helpers, the
section that calls them all, and the comments between them. Layer: coverage (SPEC §3).

## Main statements
* `exprText_of_gate`: every gate polynomial of the program has its constants in the table.
* `identityPF_text`, `helperPFs_text`: the functions of the gates and the helpers can be printed.
* `sectionPC_text`: **the section can be printed**, if the families' functions have names.

## Proof strategy
`simp` with the rules of `text_ok` goes through the section. What it needs is that each constant
that the section names is in the table; that follows from where the section takes its vectors,
tables and scalars: from the lists of the program that the table is made from.

## Assumptions
The program is clean, and the table has the names of the direct quotient (`Entries`).

## Not covered
The bodies of the families' functions, which are in `Midfall.Proofs.Coverage.Text.Native`.

## References
PLAN §3, decision 107; ADR 0009; `Midfall.Gen.Plan.Direct.Section`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen Midfall.Gen.Direct Midfall.Gen.Quotient
open Midfall.Spec.Text Midfall.Proofs

section
variable {p : ℕ} {D : Placed p} {T : Table}

/-! ### What the program names -/

/-- A scalar outside the sums of a gate is in one of the two lists of scalars. -/
theorem constPX_text (hT : Entries T D) {c : Fr p}
    (hp : DProgram.pooled c = true → c ∈ D.P.pool)
    (hs : DProgram.pooled c = false → c ∈ D.P.smalls) :
    pOk T true (constPX D c) = true := by
  unfold constPX; split
  · next h => simp only [pn, text_ok, hT.pool (hp h)]
  · next h => simp only [pn, text_ok, hT.small (hs (by simpa using h))]

/-- The scalars of an expression are among those with the shifts of its vectors. -/
theorem consts_sub (e : DExpr (Fr p)) : ∀ c ∈ e.consts, c ∈ e.constsShifts := by
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb | mul a b iha ihb =>
      simp only [DExpr.consts, DExpr.constsShifts, List.mem_append]
      rintro c (h | h); exacts [.inl (iha c h), .inr (ihb c h)]
  | _ => simp [DExpr.consts, DExpr.constsShifts]

/-- The shift of a vector of a sum is among them too. -/
theorem shift_sub (e : DExpr (Fr p)) :
    ∀ v ∈ e.sumVecs, ∀ c, v.shift = some c → c ∈ e.constsShifts := by
  induction e with
  | neg a ih => exact ih
  | add a b iha ihb | mul a b iha ihb =>
      simp only [DExpr.sumVecs, DExpr.constsShifts, List.mem_append]
      rintro v (h | h) c hc; exacts [.inl (iha v h c hc), .inr (ihb v h c hc)]
  | sum cs v => simp +contextual [DExpr.sumVecs, DExpr.constsShifts]
  | _ => simp [DExpr.sumVecs]

/-- **A vector without shift that some gate uses is one of the program's vectors.** -/
theorem base_mem (h : Clean D.P) {g : GateFn (Fr p)} (hg : g ∈ D.P.gates) :
    (∀ v ∈ g.expr.sumVecs, v.base ∈ D.P.vectors ∧ v ∈ D.P.vectors) ∧
    ∀ t ∈ g.expr.tables, t.1 ∈ D.P.vectors ∧ t.2 ∈ D.P.vectors := by
  have used : ∀ v ∈ D.P.bases, v ∈ D.P.usedBases → v ∈ D.P.vectors := fun v h1 h2 =>
    List.mem_append_left _ (List.mem_filter.2 ⟨h1, by simpa using h2⟩)
  obtain ⟨h1, h2⟩ := h.vecs g hg
  refine ⟨fun v hv => ?_, fun t ht => ?_⟩
  · have hb : v.base ∈ D.P.vectors := used _ (h1 v hv) (List.mem_flatMap.2 ⟨g, hg,
      List.mem_map.2 ⟨v, List.mem_append_left _ hv, rfl⟩⟩)
    refine ⟨hb, ?_⟩
    cases hs : v.shift with
    | none => rwa [base_of_none hs] at hb
    | some c =>
        refine List.mem_append_right _ ?_
        simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
        exact ⟨⟨g, hg, hv⟩, by simp [hs]⟩
  · have key : ∀ w ∈ [t.1, t.2], w ∈ D.P.bases → w ∈ D.P.vectors := fun w hw hb =>
      used w hb (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨w, List.mem_append_right _
        (List.mem_flatMap.2 ⟨t, ht, hw⟩), base_of_none (h.base w hb).1⟩⟩)
    exact ⟨key _ (by simp) (h2 t ht).1, key _ (by simp) (h2 t ht).2⟩

/-- **Every gate polynomial of the program has its constants in the table.** -/
theorem exprText_of_gate (hT : Entries T D) (h : Clean D.P) {g : GateFn (Fr p)}
    (hg : g ∈ D.P.gates) : ExprText T D g.gate g.expr := by
  -- Strategy: a statement about the lists of the whole expression goes down to its parts, so the
  -- induction is on an expression whose lists are in the program's lists.
  have key : ∀ e : DExpr (Fr p), (∀ s ∈ e.reads, s ∈ usedReads D) →
      (∀ c ∈ e.consts, pOk T true (constPX D c) = true) → (∀ c ∈ e.runs, c ∈ D.P.runs) →
      (∀ v ∈ e.sumVecs, v ∈ D.P.vectors) → (∀ t ∈ e.tables, (g.gate, t) ∈ D.P.tables) →
      ExprText T D g.gate e := by
    intro e
    induction e with
    | const c => exact fun _ hc _ _ _ => hc c (by simp [DExpr.consts])
    | one => exact fun _ _ _ _ _ => trivial
    | read s => exact fun hr _ _ _ _ => hT.read (hr s (by simp [DExpr.reads]))
    | neg a ih => exact ih
    | add a b iha ihb | mul a b iha ihb =>
        simp only [DExpr.reads, DExpr.consts, DExpr.runs, DExpr.sumVecs, DExpr.tables,
          List.forall_mem_append]
        exact fun h1 h2 h3 h4 h5 => ⟨iha h1.1 h2.1 h3.1 h4.1 h5.1, ihb h1.2 h2.2 h3.2 h4.2 h5.2⟩
    | sum cs v => exact fun _ _ h3 h4 _ =>
        ⟨hT.run (h3 _ (by simp [DExpr.runs])), hT.vec (h4 _ (by simp [DExpr.sumVecs]))⟩
    | pairs cs x y => exact fun _ _ h3 _ h5 =>
        ⟨hT.run (h3 _ (by simp [DExpr.runs])), hT.table (h5 _ (by simp [DExpr.tables]))⟩
  refine key g.expr ?_ ?_ ?_ (fun v hv => ((base_mem h hg).1 v hv).2) ?_
  · intro s hs
    simp only [usedReads, List.mem_mergeSort, List.mem_eraseDups, List.mem_append,
      List.mem_flatMap]
    exact .inl ⟨g, hg, hs⟩
  · intro c hc
    refine constPX_text hT (fun hp => ?_) fun hp => ?_
    · simp only [DProgram.pool, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
      exact ⟨⟨g, hg, consts_sub _ c hc⟩, hp⟩
    · simp only [DProgram.smalls, List.mem_eraseDups, List.mem_filter, List.mem_append,
        List.mem_flatMap]
      exact ⟨.inl ⟨g, hg, hc⟩, by simp [hp]⟩
  · intro c hc
    simp only [DProgram.runs, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨g, hg, hc⟩
  · intro t ht
    simp only [DProgram.tables, List.mem_eraseDups, List.mem_flatMap, List.mem_map]
    exact ⟨g, hg, t, ht, rfl⟩

/-! ### The functions -/

/-- The first line of a function: it returns if `r` is 0. -/
theorem leave_text (hT : Entries T D) {what : String} (h : plain what = true) :
    codeOk T true (leavePC what) = true := by
  have v : nameOk T "r" = true := hT.var _ (by simp only [text_ok])
  have hn : noteOk s!"never taken (r != 0); keeps this {what} a separate function" = true := by
    simp only [text_ok, h]
  rw [leavePC, codeOk_post hn]
  simp only [pv, text_ok, v]

/-- **The function of an identity can be printed.** -/
theorem identityPF_text (hT : Entries T D) (h : Clean D.P) {g : GateFn (Fr p)} {j : Nat}
    (hg : (g, j) ∈ D.P.gates.zipIdx) : fnOk T (identityPF D j g) = true := by
  have v : nameOk T "r" = true := hT.var _ (by simp only [text_ok])
  have w : nameOk T (reg 0) = true := hT.var _ (varOk_reg 0)
  have hg' : g ∈ D.P.gates := List.fst_mem_of_mem_zipIdx hg
  have hj : D.P.m - 1 - j < D.P.m := by
    have := (List.mem_zipIdx hg).2.1
    simp only [DProgram.m]; omega
  have hpre : (((identityNote D j g).map fun s => c' (note s)).all (triviaOk true)) = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp, c', text_ok]
  have hn : nameOk T (identityName j) = true := hT.var _ (by
    simp only [identityName, idxName, text_ok])
  have hf : codeOk T true (foldPC' D g.target j (pv (reg 0))) = true := by
    cases ht : g.target with
    | main => simp only [foldPC', powerPX, targetName, pn, pv, paddmod, pmulmod, text_ok, v, w,
        hT.main, hT.power hj]
    | sel s => simp only [foldPC', powerPX, pn, pv, paddmod, pmulmod, text_ok, v, w,
        hT.bucket (h.target g hg' s ht), hT.power hj]
  simp only [identityPF, text_ok, hpre, hn, v, identityBody,
    leave_text hT (what := "identity") (by simp only [text_ok]), hf,
    gen_text hT _ (exprText_of_gate hT h hg').strip 0 0]

/-- Comments before the first function of a list. -/
theorem headed_text {t : List String} {fs : List PFn} (ht : ∀ s ∈ t, noteOk s = true)
    (h : ∀ f ∈ fs, fnOk T f = true) : ∀ f ∈ headed t fs, fnOk T f = true := by
  cases fs with
  | nil => simp [headed]
  | cons f fs =>
      have hf := h f (by simp)
      have ht' : ((t.map Trivia.comment).all (triviaOk true)) = true := by
        simpa only [List.all_map, List.all_eq_true, Function.comp, text_ok] using ht
      simp only [headed, List.forall_mem_cons]
      refine ⟨?_, fun f' h' => h f' (by simp [h'])⟩
      simp only [fnOk_eq, List.all_append, ht', Bool.true_and] at hf ⊢
      exact hf

/-- **The helpers can be printed.** -/
theorem helperPFs_text (hT : Entries T D) : ∀ f ∈ helperPFs D, fnOk T f = true := by
  have hv := helperVars hT
  simp only [helperPFs, List.forall_mem_append]
  refine ⟨⟨headed_text ?_ ?_, headed_text ?_ ?_⟩, headed_text ?_ ?_⟩
  · simp only [List.forall_mem_cons, text_ok, List.not_mem_nil, false_implies]
  · refine List.forall_mem_map.2 fun n _ => ?_
    simp only [sumPF, text_ok, hT.var _ (varOk_sumName n), sumBody_text hT, hv "coeffs" (by simp),
      hv "exprs" (by simp), hv "s" (by simp)]
  · simp only [List.forall_mem_cons, text_ok, List.not_mem_nil, false_implies]
  · refine List.forall_mem_map.2 fun n _ => ?_
    simp only [degreePF, text_ok, hT.var _ (varOk_degreeName n), degreeBody_text hT,
      hv "coeffs" (by simp), hv "t" (by simp), hv "s" (by simp)]
  · simp only [List.forall_mem_cons, text_ok, List.not_mem_nil, false_implies]
  · refine List.forall_mem_map.2 fun n _ => ?_
    simp only [productPF, text_ok, hT.var _ (varOk_productName n.1 n.2), productBody_text hT,
      hv "xs" (by simp), hv "ys" (by simp), hv "t" (by simp)]

/-! ### The parts of the section -/

/-- A name of a constant is plain. -/
theorem plain_of_cap {x : String} (h : capOk x = true) : plain x = true := by
  simp only [capOk, capWord, Bool.and_eq_true] at h
  refine List.all_eq_true.2 fun c hc => ?_
  have := List.all_eq_true.1 h.2 c hc
  simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.le_iff_toNat_le,
    ge_iff_le] at this
  rw [plainChar_iff]
  have e : c.toNat = c.val.toNat := rfl
  rcases this with ((h | h) | h) | h
  · have := h.1; have := h.2; simp at *; omega
  · have := h.1; have := h.2; simp at *; omega
  · have := h.1; have := h.2; simp at *; omega
  · subst h; decide

/-- The variables of the section. -/
theorem sectionVars (hT : Entries T D) :
    ∀ x ∈ ["y", "r", "q_r", "q_o", "q_p", "q_y_pow", "q_i"], nameOk T x = true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hT.var _ (by simp only [text_ok])

/-- A loop over words can be printed, if its body can. -/
theorem wordLoop_text {i : String} (hi : nameOk T i = true) {n : Nat} {body : Nat → List PCode}
    {lay : ForLayout} (h : okL T (lay != .flat) (body 0) = true) :
    codeOk T true (wordLoop i n body lay) = true := by
  simp only [wordLoop, pv, pd, pm, padd, text_ok, hi, h]

/-- The sums are set to 0. -/
theorem zeroPC_text (hT : Entries T D) : codeOk T true (zeroPC D) = true := by
  have hv := sectionVars hT "q_o" (by simp)
  unfold zeroPC
  dsimp only
  split
  · simp only [pn, pd, text_ok, hT.main]
  · next h =>
      have hb := hT.bucket (s := 0) (by omega)
      rw [codeOk_pre, wordLoop_text hv (by
        simp only [pn, pv, pd, padd, text_ok, hv]; exact hb)]
      simp only [c', text_ok]

/-- **A limb of a named vector is an evaluation with a name.** -/
theorem read_mem {v : Limbs (Fr p)} (hv : v ∈ D.P.vectors) {i : Nat} (hi : i < v.len) :
    v.read i ∈ usedReads D := by
  simp only [usedReads, List.mem_mergeSort, List.mem_eraseDups, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range]
  exact .inr ⟨v, hv, i, hi, rfl⟩

/-- An evaluation in a comment is plain. -/
theorem plain_sym {s : Read} (h : s ∈ usedReads D) : plain s.sym = true := by
  have hc : capOk s.name = true := nameParts_cap (D := D) _ (List.mem_of_getElem? (i := 3) rfl) _
    (List.mem_map.2 ⟨s, h, rfl⟩)
  simp only [capOk, capWord, Bool.and_eq_true] at hc
  have low : ∀ n < 128, ((Char.ofNat n).isAlphanum || Char.ofNat n == '_') = true →
      plainChar (Char.ofNat n).toLower = true := by decide
  have e : s.sym.toList = (s.name.toList.drop 3).map Char.toLower := by
    rw [Read.sym, String.toLower, String.toList_map, String.Slice.toString_eq,
      String.toList_copy_drop]
  rw [plain, e, List.all_map, List.all_eq_true]
  intro c hc'
  have h1 := List.all_eq_true.1 hc.2 c (List.mem_of_mem_drop hc')
  have h2 : c.toNat < 128 := by
    have e : c.toNat = c.val.toNat := rfl
    simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.le_iff_toNat_le,
      ge_iff_le] at h1
    rcases h1 with ((h | h) | h) | h
    · have := h.2; simp at *; omega
    · have := h.2; simp at *; omega
    · have := h.2; simp at *; omega
    · subst h; decide
  have := low c.toNat h2
  rw [Char.ofNat_toNat] at this
  exact this h1

/-- **The copy of a vector can be printed.** -/
theorem copyPC_text (hT : Entries T D) {v : Limbs (Fr p)} (hv : v ∈ D.P.vectors) :
    okL T true (copyPC D v) = true := by
  -- Strategy: the runs cover the limbs, so the first and the last limb of a run are limbs of the
  -- vector; their names are in the table, and are plain in the comment.
  have name : plain (D.P.vecName v) = true :=
    plain_of_cap (nameParts_cap (D := D) _ (List.mem_of_getElem? (i := 4) rfl) _
      (List.mem_map.2 ⟨v, hv, rfl⟩))
  have dst : ∀ i, pOk T true (plusWords (vecPX D v) i) = true := fun i => by
    unfold plusWords; split <;> simp only [vecPX, pn, padd, pm, text_ok, hT.vec hv]
  have src : ∀ i < v.len, pOk T true (readPX D (v.read i)) = true := fun i hi => by
    simp only [readPX, pn, text_ok, hT.read (read_mem hv hi)]
  have run : ∀ i n, 0 < n → i + n ≤ v.len →
      codeOk T true (Midfall.Gen.Direct.copyRunPC D v i n) = true := by
    intro i n hn hi
    have s0 := plain_sym (read_mem hv (i := i) (by omega))
    have s1 := plain_sym (read_mem hv (i := i + n - 1) (by omega))
    unfold Midfall.Gen.Direct.copyRunPC
    dsimp only
    split
    · rw [codeOk_post (noteOk_plain (by simp only [text_ok, name, s0]))]
      simp only [text_ok, dst, src i (by omega)]
    · rw [codeOk_post (noteOk_plain (by simp only [text_ok, name, s0, s1]))]
      simp only [text_ok, dst, src i (by omega)]
  rw [copyPC, okL_map]
  rintro ⟨n, k⟩ hk
  have hl := Midfall.Proofs.Quotient.Direct.runLens_sum
    ((List.range v.len).map fun i => D.addr (v.read i))
  have hp := Nat.pos_of_ne_zero (Midfall.Proofs.Quotient.Direct.runLens_pos
    ((List.range v.len).map fun i => D.addr (v.read i)) n (List.fst_mem_of_mem_zipIdx hk))
  generalize runLens ((List.range v.len).map fun i => D.addr (v.read i)) = ns at hk hl hp ⊢
  refine run _ _ hp ?_
  have hk' : ns[k]? = some n := List.mem_zipIdx_iff_getElem?.1 hk
  have hlt := (List.getElem?_eq_some_iff.1 hk').1
  have e : ns = ns.take k ++ n :: ns.drop (k + 1) := by
    have := (List.getElem?_eq_some_iff.1 hk').2
    rw [← this, List.getElem_cons_drop, List.take_append_drop]
  have := congrArg List.sum e
  simp only [List.sum_append, List.sum_cons, hl, List.length_map, List.length_range] at this
  dsimp only
  omega

/-- The copies of all vectors that are not read in place. -/
theorem copiesPC_text (hT : Entries T D) : okL T true (copiesPC D) = true := by
  rw [copiesPC, okL_prePC _ _ (by simp only [c', text_ok]), okL_flatMap]
  exact fun v hv => copyPC_text hT (List.mem_filter.1 hv).1

/-- **The powers of `y` can be printed.** -/
theorem powersPC_text (hT : Entries T D) : codeOk T true (powersPC D) = true := by
  have hv := sectionVars hT
  simp only [powersPC, c', pn, pv, pd, pm, padd, pmulmod, text_ok, hT.powers, hv "q_p" (by simp),
    hv "q_y_pow" (by simp), hv "y" (by simp), hv "q_r" (by simp)]

/-- **A shifted vector can be printed.** -/
theorem shiftPC_text (hT : Entries T D) (h : Clean D.P) {v : Limbs (Fr p)}
    (hv : v ∈ D.P.shifted) : codeOk T true (shiftPC D v) = true := by
  have hi := sectionVars hT "q_i" (by simp)
  have hr := sectionVars hT "q_r" (by simp)
  have hv' : v ∈ D.P.vectors := List.mem_append_right _ hv
  simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, List.mem_flatMap] at hv
  obtain ⟨⟨g, hg, hvg⟩, hs⟩ := hv
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  have hb := hT.vec ((base_mem h hg).1 v hvg).1
  have hk : pOk T true (constPX D c) = true := constPX_text hT
    (fun hp => List.mem_eraseDups.2 (List.mem_filter.2
      ⟨List.mem_flatMap.2 ⟨g, hg, shift_sub _ v hvg c hc⟩, hp⟩))
    (fun hp => List.mem_eraseDups.2 (List.mem_filter.2
      ⟨List.mem_append_right _ (List.mem_filterMap.2 ⟨v, hv', hc⟩), by simp [hp]⟩))
  rw [shiftPC, codeOk_pre, wordLoop_text hi]
  · simp only [c', text_ok]
  · simp only [hc, Option.getD_some, vecPX, pn, pv, padd, paddmod, text_ok, hi, hr, hT.vec hv', hb]
    exact hk

/-- **The call for a table of products can be printed.** -/
theorem tablePC_text (hT : Entries T D) (h : Clean D.P) {t : Nat × Limbs (Fr p) × Limbs (Fr p)}
    (ht : t ∈ D.P.tables) : codeOk T true (tablePC D t) = true := by
  have hn := hT.table ht
  simp only [DProgram.tables, List.mem_eraseDups, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨g, hg, u, hu, rfl⟩ := ht
  have := (base_mem h hg).2 u hu
  simp only [tablePC, vecPX, pn, c', text_ok, hT.var _ (varOk_productName _ _), hn,
    hT.vec this.1, hT.vec this.2]

/-- The call of a function of the section can be printed, if the function has a name. -/
theorem callPC_text (hT : Entries T D) {f : PFn} (hf : varOk f.name = true) :
    codeOk T true (callPC f) = true := by
  simp only [callPC, pv, text_ok, hT.var _ hf, sectionVars hT "q_r" (by simp)]

/-- **The calls of the gates' functions can be printed**, with what each gate needs before its first
    identity. -/
theorem gatesPC_text (hT : Entries T D) (h : Clean D.P) : ∀ (gs : List (GateFn (Fr p) × Nat))
    (last : Option Nat), okL T true (gatesPC D last gs) = true
  | [], _ => rfl
  | (g, j) :: gs, last => by
      have hc : codeOk T true (callPC (identityPF D j g)) = true := callPC_text hT (by
        simp only [identityPF, identityName, idxName, text_ok])
      have hb : okL T true (beforeGate D g.gate) = true := by
        rw [beforeGate, okL_append, Bool.and_eq_true, okL_map, okL_map]
        exact ⟨fun v hv => shiftPC_text hT h (List.mem_filter.1 hv).1,
          fun t ht => tablePC_text hT h (List.mem_filter.1 ht).1⟩
      rw [gatesPC, okL_append, gatesPC_text hT h gs]
      split
      · simp only [text_ok, hc]
      · rw [okL_prePC _ _ (by simp only [c', text_ok])]
        simp only [text_ok, hc, hb]

/-- The result can be printed. -/
theorem resultPC_text (hT : Entries T D) : codeOk T true (resultPC D) = true := by
  simp only [resultPC, c', pn, pd, pv, paddmod, text_ok, hT.quotEval, hT.main,
    sectionVars hT "q_r" (by simp)]

/-- The comment before the section is harmless. -/
theorem sectionTrivia_text : (sectionTrivia D).all (triviaOk true) = true := by
  simp only [sectionTrivia, c', text_ok]

/-- **The section can be printed**, if the families' functions have names. -/
theorem sectionPC_text (hT : Entries T D) (h : Clean D.P) {fams : List PFn}
    (hf : ∀ f ∈ fams, varOk f.name = true) : codeOk T true (sectionPC D fams) = true := by
  have hv := sectionVars hT
  have hc : okL T true (fams.map callPC) = true := (okL_map _ _).2 fun f h' =>
    callPC_text hT (hf f h')
  rw [sectionPC, codeOk_pre, sectionTrivia_text, codeOk_block]
  simp only [okL_append, okL_cons, okL_nil, zeroPC_text hT, copiesPC_text hT, powersPC_text hT,
    loadR_text hT (x := "q_r") (by simp only [text_ok]), Bool.true_and, Bool.and_true]
  rw [okL_prePC _ _ (by simp only [c', text_ok])]
  simp only [okL_append, okL_cons, okL_nil, gatesPC_text hT h, hc, resultPC_text hT, pn, pv, c',
    text_ok, hv "y" (by simp), hv "r" (by simp), hT.y, hT.modulus]

end

end Midfall.Proofs.Coverage.Text.Direct
