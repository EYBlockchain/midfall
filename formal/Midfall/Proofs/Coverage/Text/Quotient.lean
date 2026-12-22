import Midfall.Proofs.Coverage.Text.Native
import Midfall.Proofs.Quotient.Total

/-!
# Midfall.Proofs.Coverage.Text.Quotient: the compiled quotient passes the text test

## Purpose
From the compiler's success to the text test: the quotient block that `quotientParts` returns can be
printed and read back. Layer: coverage (SPEC §3).

## Main definitions
* `TokenOk`: the constant `INSTANCE_EVAL_MPTR` has the value that the compiler prints it for.
* `QuotientAgree`: the quotient's addresses are the memory map's.

## Main statements
* `words_lower`: the words of a lowered expression are good.
* `permOk`, `lookupsOk`, `trashOk`, `identsOk`: so are the plans made from them.
* `codeOk_compiled`: the quotient block passes the test, and the helper functions are three known
  ones.

## Proof strategy
Every word that the compiler prints comes from `evalWord`, or is an address printed as a number.
`evalWord` writes a name only for the instance column. The two other named constants of the block,
`Y_MPTR` and `SELECTOR_ACC_MPTR`, are where the interpreter reads by `checkMap`.

## Assumptions
`TokenOk`, `QuotientAgree`: proved for the planner's records in `…Text.Values`.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Gen/Plan/Quotient/{Plans,Parts}.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Spec.Text Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient (mapM_ok forall₂_mem toQL_encode)
variable {m : LayoutPlan} {code cert : Nat} {p : ℕ}

section Lower
variable {T : Table} {cs : ConstraintSystem (Fr p)} {L : QLayout}

/-- The constant of the instance column's evaluation is declared with the layout's address. -/
def TokenOk (T : Table) (L : QLayout) : Prop :=
  fmtOk T (L.token instanceEvalToken) (.name "INSTANCE_EVAL_MPTR") = true

/-- **The word of a column's evaluation is good.** It is written as a name only for the instance
    column. -/
theorem word_eval (ht : TokenOk T L) {k : ColKind} {c : Nat} {rot : Int} {w : EvalWord}
    (h : evalWord cs L k c rot = .ok (some w)) : WordOk T w := by
  have h1 : ∀ {o : Option Nat}, (match o with
      | some a => .ok (some (.at a))
      | none => .error (.missingEval c rot) : Except QError (Option EvalWord)) = .ok (some w) →
        WordOk T w := fun {o} h => by
    cases o with
    | none => cases h
    | some a => cases h; rfl
  unfold evalWord at h
  cases k with
  | advice => exact h1 h
  | fixed =>
      dsimp only at h
      split at h
      · cases h
      · exact h1 h
  | «instance» =>
      dsimp only at h
      split at h
      · exact h1 h
      · cases h; exact ht
  | challenge =>
      dsimp only at h
      split at h <;> cases h
      rfl

/-- The word of a query is good. -/
theorem words_query (ht : TokenOk T L) {ok : Bool} {k : ColKind} {c : Nat} {rot : Int} {e : NExpr}
    (h : queryN cs L ok k c rot = .ok e) : WordsOk T e := by
  unfold queryN at h
  split at h
  · cases hw : evalWord cs L k c rot with
    | error => rw [hw] at h; cases h
    | ok w =>
        rw [hw] at h
        cases w with
        | none => cases h; trivial
        | some w => cases h; exact word_eval ht hw
  · cases h

/-- **The words of a lowered expression are good.** -/
theorem words_lower (ht : TokenOk T L) : ∀ {x : Expression (Fr p)} {e : NExpr},
    lowerN cs L x = .ok e → WordsOk T e
  | .constant _, _, h => by rw [lowerN] at h; cases h; trivial
  | .selector _, _, h => by rw [lowerN] at h; cases h
  | .fixed _, _, h | .advice _, _, h | .instance _, _, h | .challenge _, _, h => by
      rw [lowerN] at h; exact words_query ht h
  | .negated a, e, h => by
      rw [lowerN] at h
      obtain ⟨x, h1, h⟩ := bind_ok h
      cases h
      have := words_lower (x := a) ht h1
      exact this
  | .scaled a _, e, h => by
      rw [lowerN] at h
      obtain ⟨x, h1, h⟩ := bind_ok h
      cases h
      have := words_lower (x := a) ht h1
      exact this
  | .sum a b, _, h | .product a b, _, h => by
      rw [lowerN] at h
      obtain ⟨x, h1, h⟩ := bind_ok h
      obtain ⟨y, h2, h⟩ := bind_ok h
      cases h; exact ⟨words_lower ht h1, words_lower ht h2⟩

/-- So are the words of a list of expressions. -/
theorem words_all {W : QWords} (ht : TokenOk T W.toQLayout) {xs : Array (Expression (Fr p))}
    {es : List NExpr} (h : lowerAll cs W xs = .ok es) : ∀ e ∈ es, WordsOk T e := fun e he => by
  obtain ⟨x, -, hx⟩ := forall₂_mem (mapM_ok h) e he
  exact words_lower ht (mapError_ok hx)

variable {W : QWords} {deg : Nat}

/-- **The plan of the permutation has good words.** -/
theorem permOk (ht : TokenOk T W.toQLayout) {q : PermPlan} (h : permPlan cs deg W = .ok q) :
    PermOk T q := by
  unfold permPlan at h
  obtain ⟨vals, hv, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  refine ⟨fun v hm w hw => ?_, ?_, ?_⟩
  · obtain ⟨c, -, hc⟩ := forall₂_mem (mapM_ok hv) v hm
    exact word_eval ht (hw ▸ mapError_ok hc)
  · simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩; rfl
  · simp only [List.mem_map]
    rintro _ ⟨z, -, rfl⟩
    refine ⟨rfl, rfl, fun w hw => ?_⟩
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hw
    rfl

/-- **The plan of a lookup has good words.** -/
theorem lookupOk (ht : TokenOk T W.toQLayout) {i : Nat} {l : LogupBatchedArgument (Fr p)}
    {w : Nat × List Nat × Nat × Nat} {q : LookupPlan} (h : lookupPlan cs deg W i l w = .ok q) :
    LookupOk T q := by
  unfold lookupPlan at h
  split at h <;> [skip; cases h]
  obtain ⟨c, -, h⟩ := bind_ok h
  obtain ⟨chunks, hc, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨tab, h1, h⟩ := bind_ok h
  obtain ⟨sel, h2, h⟩ := bind_ok h
  cases h
  refine ⟨rfl, ?_, rfl, rfl, fun ins hi es he => ?_, words_all ht h1,
    words_lower ht (mapError_ok h2)⟩
  · simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩; rfl
  · obtain ⟨_, -, h3⟩ := forall₂_mem (mapM_ok hc) ins hi
    obtain ⟨_, -, h4⟩ := forall₂_mem (mapM_ok h3) es he
    exact words_all ht h4

/-- So have the plans of all lookups. -/
theorem lookupsOk (ht : TokenOk T W.toQLayout) {ls : List LookupPlan}
    (h : lookupPlans cs deg W = .ok ls) : ∀ l ∈ ls, LookupOk T l := fun l hl => by
  unfold lookupPlans at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := forall₂_mem (mapM_ok h) l hl
  exact lookupOk ht h

/-- **The records of the trash arguments are good.** -/
theorem trashOk (ht : TokenOk T W.toQLayout) {ts : List QTrash}
    (h : trashTerms cs W = .ok ts) : ∀ t ∈ ts, TrashOk T t := fun t hm => by
  unfold trashTerms at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := forall₂_mem (mapM_ok h) t hm
  unfold trashTerm at h
  obtain ⟨es, h1, h⟩ := bind_ok h
  obtain ⟨s, h2, h⟩ := bind_ok h
  cases h
  have hc := out_compress (T := T) (hp := true) (ch := "q_trash_tau") (by simp only [varLit])
    (words_all ht h1) (acc := none) (by simp) namesOk_nil
  have hs := out_emit (vOk_eval (hp := true) (words_lower ht (mapError_ok h2))) hc.2
  exact ⟨hc.1, hs.1, hs.2⟩

/-- **The records of the gates are good.** -/
theorem identsOk {P : Program p} {gs : List (Form × NExpr)} (hg : ∀ g ∈ gs, WordsOk T g.2)
    {f : Form} {is : List QIdent} (h : identsOf P gs f = .ok is) : ∀ i ∈ is, IdentOk T i :=
  fun i hi => by
    obtain ⟨x, hx, h⟩ := forall₂_mem (mapM_ok h) i hi
    unfold boundIdent at h
    split at h <;> cases h
    exact identOk_gate (hg _ (List.of_mem_zip (List.mem_filter.1 hx).1).1) _ _

/-- The words of the gates' expressions are good. -/
theorem words_program (ht : TokenOk T W.toQLayout) {P : Program p} {gs : List (Form × NExpr)}
    (h : quotientProgram cs deg W = .ok (P, gs)) : ∀ g ∈ gs, WordsOk T g.2 := fun g hg => by
  unfold quotientProgram at h
  obtain ⟨es, he, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  obtain ⟨_, -, hx⟩ := forall₂_mem (mapM_ok he) g.2 (List.of_mem_zip hg).2
  exact words_lower ht (mapError_ok hx)
end Lower

/-- What the quotient's addresses have to agree on with the memory map. -/
structure QuotientAgree (m : LayoutPlan) (A : QuotientMap) extends
    NativeAgree m A.toNativePlan where
  tau : m.slot .trash = A.tau
  y : m.slot .y = A.y
  yData : ∃ i, A.y = A.dataBase + 32 * i
  quotEval : m.slot .quotientEval = A.quotEval
  /-- The interpreter's way to add up. The direct quotient has its own record of addresses. -/
  fold : A.fold = .horner

/-- Functions one after the other. -/
theorem cstsOk_fns (T : Table) (fs : List PFn) :
    cstsOk T true (fs.flatMap PFn.toCst) = fs.all (fnOk T) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.flatMap_cons, cstsOk_append, ih, List.all_cons, fnOk]

/-- The helper functions of the quotient. -/
theorem fnOk_qHelper {f : PFn} (h : f ∈ [qPow5PF, qLimb7PF false, qLimb7PF true]) :
    fnOk (tab m code cert) f = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · simp only [qPow5PF, text_ok]
  all_goals simp only [qLimb7PF, limb7Coeffs, ite_true, Bool.false_eq_true, ite_false,
    List.zip_cons_cons, List.zip_nil_right, text_ok]

/-- **The quotient block that the compiler returns can be printed.** -/
theorem codeOk_compiled {cs : ConstraintSystem (Fr p)} {W : QWords} {deg : Nat} {A : QuotientMap}
    {K : KeyWords} {c : Program p × List (Form × NExpr)} {q : QuotientParts p} {b : QuotientBlock}
    (ht : TokenOk (tab m code cert) W.toQLayout) (hA : QuotientAgree m A)
    (hc : quotientProgram cs deg W = .ok c) (hq : quotientParts cs deg W A K c = .ok q)
    (hb : q.block = .ok b) :
    codeOk (tab m code cert) true (quotientBlockPC b.cfg b.prog b.parts) = true ∧
      ∀ f ∈ b.helpers, f ∈ [qPow5PF, qLimb7PF false, qLimb7PF true] := by
  obtain ⟨P, gs⟩ := c
  have hg := words_program ht hc
  unfold quotientParts at hq
  obtain ⟨perm, h1, hq⟩ := bind_ok hq
  obtain ⟨ls, h2, hq⟩ := bind_ok hq
  obtain ⟨ts, h3, hq⟩ := bind_ok hq
  obtain ⟨_, h4, hq⟩ := bind_ok hq
  obtain ⟨inl, h5, hq⟩ := bind_ok hq
  obtain ⟨nat, h6, hq⟩ := bind_ok hq
  cases hq
  unfold QuotientParts.block baseProg at hb
  obtain ⟨prog, h7, hb⟩ := bind_ok hb
  cases hb
  split at h7 <;> cases h7
  rename_i h8
  have hlen : (encodeProg prog).length = P.bytes.length := by rw [toQL_encode h8]; rfl
  unfold checkMap at h4
  split at h4 <;> [cases h4; skip]
  rename_i hf
  simp only [List.find?_eq_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hf
  obtain ⟨m1, m2, -⟩ := hf
  have hF : FoldOk (tab m code cert) A.toMainMap A.fold := by rw [hA.fold]; trivial
  refine ⟨codeOk_quotient ?_ ?_ hA.quotEval ?_ ?_ ?_, fun f hf => (List.mem_filter.1 hf).1⟩
  · rw [hlen]; exact hA.sel.trans m2.symm
  · rw [hlen, m1, hA.y]
    obtain ⟨i, hi⟩ := hA.yData
    simp only [interpCfg, dataIx, hi]
    omega
  · exact (okL_flatMap _ _).2 fun i hi => okL_ident hA.sel (identsOk hg h5 i hi)
  · intro k
    cases k with
    | perm =>
        change okL _ true (if perm.vals.isEmpty then [] else _) = true
        split
        · rfl
        · exact okL_perm hA.toNativeAgree hF (permOk ht h1)
    | lookup => exact okL_lookupBody hA.toNativeAgree hF (lookupsOk ht h2)
    | ident k =>
        change okL _ true (((nat[k]?).map _).getD []) = true
        cases hk : nat[k]? with
        | none => rfl
        | some i => exact okL_ident hA.sel (identsOk hg h6 i (List.mem_of_getElem? hk))
  · change okL _ true (if ts.isEmpty then [] else _) = true
    split
    · rfl
    · simp only [okL_cons, codeOk_trash hF hA.tau (trashOk ht h3)]
      rfl

end Midfall.Proofs.Coverage.Text
