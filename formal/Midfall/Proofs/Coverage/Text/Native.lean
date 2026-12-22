import Midfall.Proofs.Coverage.Text.Steps

/-!
# Midfall.Proofs.Coverage.Text.Native: the native bodies of the quotient pass the text test

## Purpose
The permutation, the lookups, the gates outside the interpreter and the trash arguments can be
printed and read back, for every plan with good words. Layer: coverage (SPEC §3).

## Main definitions
* `NativeAgree`: the quotient's addresses are the memory map's.
* `PermOk`, `LookupOk`, `TrashOk`: the words of a plan are good.

## Main statements
* `okL_perm`, `okL_lookupBody`, `okL_ident`, `codeOk_trash`: the bodies pass the test.

## Proof strategy
`simp` with `text_ok` for the frames; `Midfall.Proofs.Coverage.Text.Steps` for the straight-line
code in them; induction for the copies (`okL_copyRuns`) and for the inputs of a lookup.

## Assumptions
The hypotheses, proved for the compiler's output in `Midfall.Proofs.Coverage.Text.Quotient`.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Ir/Blocks/Quotient/{Permutation,Lookup,Steps}.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Spec.Text Midfall.Gen.Quotient
variable {m : LayoutPlan} {code cert : Nat}

/-- What the quotient's addresses have to agree on with the memory map. -/
structure NativeAgree (m : LayoutPlan) (P : NativePlan) : Prop where
  sel : m.selectorAccMptr = P.sel
  theta : m.slot .theta = P.theta
  beta : m.slot .beta = P.beta
  gamma : m.slot .gamma = P.gamma
  x : m.slot .x = P.x
  l0 : m.slot .l0 = P.l0
  lLast : m.slot .lLast = P.lLast
  lBlind : m.slot .lBlind = P.lBlind

/-! ### Folds, gates, trash -/

/-- The fold of a value into the main accumulator. -/
@[text_ok] theorem okL_mainFold (M : MainMap) (v : PExpr) :
    okL (tab m code cert) true (mainFoldPC M v) = pOk (tab m code cert) true v := by
  simp only [mainFoldPC, advancePC, text_ok]

/-- The fold of a value, given by its name. -/
theorem okL_fold (P : NativePlan) {v : String} (h : varOk v = true) :
    okL (tab m code cert) true (foldPC P v) = true := by
  simp only [foldPC, text_ok, h]

/-- The fold of a value into a selector's bucket. -/
theorem okL_selFold {M : MainMap} (h : m.selectorAccMptr = M.sel) (idx gap : Nat) :
    okL (tab m code cert) true (selFoldPC M idx gap) = true := by
  simp only [selFoldPC, advancePC, scratchPX, text_ok, h, ite_self]

/-- **A gate's identity.** -/
theorem okL_ident {M : MainMap} (h : m.selectorAccMptr = M.sel) {i : QIdent}
    (hi : IdentOk (tab m code cert) i) : okL (tab m code cert) true (identPC M i) = true := by
  have hs := okL_steps M.dataBase hi.2
  unfold identPC
  split <;> simp only [identEvalPC, scratchPX, text_ok, hs, hi.1, okL_selFold h]

/-- A trash argument's record: good lines, and good names for its two values. -/
def TrashOk (T : Table) (t : QTrash) : Prop :=
  varOk t.comp = true ∧ varOk t.sel = true ∧ ∀ s ∈ t.steps, StepOk T s

/-- **The trash arguments.** -/
theorem codeOk_trash {M : MainMap} {tau : Nat} (h : m.slot .trash = tau) {ts : List QTrash}
    (ht : ∀ t ∈ ts, TrashOk (tab m code cert) t) :
    codeOk (tab m code cert) true (trashPC M tau ts) = true := by
  simp only [trashPC, text_ok, h]
  intro t hm
  obtain ⟨h1, h2, h3⟩ := ht t hm
  simp only [trashTermPC, text_ok, h1, h2, okL_steps M.dataBase h3]

/-! ### The permutation -/

/-- A word is printed by its value, or by the name of a constant with that value. -/
def WordOk (T : Table) (w : EvalWord) : Prop := fmtOk T w.addr w.fmt = true

/-- The load of a good word. -/
theorem pOk_word {w : EvalWord} (h : WordOk (tab m code cert) w) (d : Nat) :
    pOk (tab m code cert) true (w.loadPE d) = true := by
  simp only [EvalWord.loadPE, text_ok]; exact h

/-- Copies into the scratch table, one by one or in a loop. -/
theorem okL_copyRuns (d : Nat) {dst pfx : String} (hd : varOk dst = true) (hp : preOk pfx = true)
    (k0 : Nat) : ∀ (fuel k : Nat) (es : List CopyEntry),
      (∀ e ∈ es, ∀ w, e = some w → WordOk (tab m code cert) w) →
        okL (tab m code cert) true (copyRunsPC d dst k0 pfx fuel k es) = true
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | fuel + 1, k, e :: es, h => by
      have h1 : pOk (tab m code cert) true (e.valPE d) = true := by
        cases e with
        | none => rfl
        | some w => exact pOk_word (h _ (by simp) w rfl) d
      have h2 : ∀ k, okL (tab m code cert) true (copyRunsPC d dst k0 pfx fuel k es) = true :=
        fun k => okL_copyRuns d hd hp k0 fuel k es fun e he => h e (by simp [he])
      have h3 : ∀ n k, okL (tab m code cert) true
          (copyRunsPC d dst k0 pfx fuel k (es.drop n)) = true := fun n k =>
        okL_copyRuns d hd hp k0 fuel k _ fun e he => h e (by simp [List.mem_of_mem_drop he])
      have h4 : ∀ k src stride n, codeOk (tab m code cert) true
          (copyRunPC d dst k0 k pfx src stride n) = true := fun k src stride n => by
        simp only [copyRunPC, text_ok, hd, hp, ite_self]
      rw [copyRunsPC]
      split
      · dsimp only
        split <;> simp only [text_ok, hd, h1, h2, h3, h4, ite_self]
      · simp only [text_ok, hd, h1, h2]

/-- The words of the permutation's plan are good. -/
structure PermOk (T : Table) (p : PermPlan) : Prop where
  vals : ∀ v ∈ p.vals, ∀ w, v = some w → WordOk T w
  sigmas : ∀ w ∈ p.sigmas, WordOk T w
  zs : ∀ z ∈ p.zs, WordOk T z.1 ∧ WordOk T z.2.1 ∧ ∀ w, z.2.2 = some w → WordOk T w

/-- **The permutation argument.** -/
theorem okL_perm {P : NativePlan} (A : NativeAgree m P) {p : PermPlan}
    (hp : PermOk (tab m code cert) p) : okL (tab m code cert) true (permBodyPC P p) = true := by
  have hv := fun k0 => okL_copyRuns (m := m) (code := code) (cert := cert) P.dataBase
    (dst := "q_perm_vals") (pfx := "q_perm_val_load") (by simp only [varLit])
    (by simp only [preLit]) k0 p.vals.length 0 p.vals hp.vals
  have hs := fun k0 => okL_copyRuns (m := m) (code := code) (cert := cert) P.dataBase
    (dst := "q_perm_sigmas") (pfx := "q_perm_sigma_load") (by simp only [varLit])
    (by simp only [preLit]) k0 (p.sigmas.map some).length 0 (p.sigmas.map some) (by
      simp only [List.mem_map]; rintro _ ⟨w, hw, rfl⟩ _ h; cases h; exact hp.sigmas w hw)
  have hc := fun k0 => okL_copyRuns (m := m) (code := code) (cert := cert) P.dataBase
    (dst := "q_perm_z_cur") (pfx := "q_perm_z_cur_load") (by simp only [varLit])
    (by simp only [preLit]) k0 (p.zs.map fun z => some z.1).length 0 (p.zs.map fun z => some z.1)
    (by simp only [List.mem_map]; rintro _ ⟨w, hw, rfl⟩ _ h; cases h; exact (hp.zs w hw).1)
  have hn := fun k0 => okL_copyRuns (m := m) (code := code) (cert := cert) P.dataBase
    (dst := "q_perm_z_next") (pfx := "q_perm_z_next_load") (by simp only [varLit])
    (by simp only [preLit]) k0 (p.zs.map fun z => some z.2.1).length 0
    (p.zs.map fun z => some z.2.1)
    (by simp only [List.mem_map]; rintro _ ⟨w, hw, rfl⟩ _ h; cases h; exact (hp.zs w hw).2.1)
  have hl := fun k0 => okL_copyRuns (m := m) (code := code) (cert := cert) P.dataBase
    (dst := "q_perm_z_last") (pfx := "q_perm_z_last_load") (by simp only [varLit])
    (by simp only [preLit]) k0 (p.zs.filterMap fun z => z.2.2.map some).length 0
    (p.zs.filterMap fun z => z.2.2.map some) (by
      simp only [List.mem_filterMap, Option.map_eq_some_iff]
      rintro _ ⟨z, hz, w, hw, rfl⟩ _ h; cases h; exact (hp.zs z hz).2.2 w hw)
  unfold permBodyPC
  split
  · rfl
  · simp only [permHeadPC, permTablesPC, permBoundaryPC, permContPC, permSetsPC, permColPC, tabAt,
      NativePlan.named, foldPC, text_ok, hv, hs, hc, hn, hl, A.l0, A.lLast, A.lBlind, A.beta,
      A.gamma, A.x, ite_self]
/-! ### The lookups -/

/-- The words and the expressions of a lookup's plan are good. -/
structure LookupOk (T : Table) (l : LookupPlan) : Prop where
  m : WordOk T l.m
  hs : ∀ w ∈ l.hs, WordOk T w
  z : WordOk T l.z
  zNext : WordOk T l.zNext
  chunks : ∀ c ∈ l.chunks, ∀ es ∈ c, ∀ e ∈ es, WordsOk T e
  table : ∀ e ∈ l.table, WordsOk T e
  selector : WordsOk T l.selector

variable {P : NativePlan}

/-- The lines of a list of good steps. -/
theorem okL_code {n : Names} (h : NamesOk (tab m code cert) n) :
    okL (tab m code cert) true (n.code P) = true := okL_steps _ h

/-- The compression with `theta`. -/
theorem out_theta {es : List NExpr} (h : ∀ e ∈ es, WordsOk (tab m code cert) e) {n : Names}
    (hn : NamesOk (tab m code cert) n) :
    OutOk (tab m code cert) (compress P.pow5 "q_lookup_theta" es none n) :=
  out_compress (by simp only [varLit]) h (by simp) hn

/-- Inputs that differ in their last column only. -/
theorem okL_shared {ins : List (List NExpr)}
    (h : ∀ es ∈ ins, ∀ e ∈ es, WordsOk (tab m code cert) e) (base : Nat) :
    okL (tab m code cert) true (sharedPrefixPC P ins base) = true := by
  have hv := out_theta (P := P) (es := (ins.headD []).dropLast) (fun e he => by
    cases ins with
    | nil => simp at he
    | cons es ins => exact h es (by simp) e (List.mem_of_mem_dropLast he)) namesOk_nil
  have hu := out_fresh (f := (.mul · (.nm (compress P.pow5 "q_lookup_theta"
    ((ins.headD []).dropLast) none {}).1) "q_lookup_theta")) hv.2 fun x hx =>
      ⟨hx, by simp only [QStep.reads, QArg.reads, List.cons_append, List.nil_append,
        List.forall_mem_cons, hv.1, varLit, List.not_mem_nil, false_implies, implies_true,
        and_self], trivial⟩
  simp only [sharedPrefixPC, text_ok, okL_code hu.2, hu.1]

/-- Inputs one by one, with the lines they share computed once. -/
theorem okL_inputList : ∀ (i : Nat) {ins : List (List NExpr)} {n : Names},
    (∀ es ∈ ins, ∀ e ∈ es, WordsOk (tab m code cert) e) → NamesOk (tab m code cert) n →
      okL (tab m code cert) true (inputListPC P i ins n) = true
  | _, [], _, _, _ => rfl
  | i, es :: rest, n, h, hn => by
      have hv := out_theta (P := P) (h es (by simp)) hn
      have h1 := okL_steps P.dataBase fun s hs => hv.2 s (List.mem_of_mem_drop
        (i := n.lines.length) hs)
      have h2 := okL_inputList (i + 1) (ins := rest)
        (fun es he => h es (List.mem_cons_of_mem _ he)) hv.2
      simp only [inputListPC, okL_append, okL_cons, h1, h2]
      simp only [text_ok, hv.1]

/-- **A lookup's three groups of identities.** -/
theorem codeOk_lookup {l : LookupPlan} (h : LookupOk (tab m code cert) l) (M : Nat) :
    codeOk (tab m code cert) true (lookupPC P M l) = true := by
  have hf := okL_fold (m := m) (code := code) (cert := cert) P (v := "q_lookup_eval")
    (by simp only [varLit])
  have hw := fun {w : EvalWord} (h : WordOk (tab m code cert) w) => pOk_word h P.dataBase
  have hb : codeOk (tab m code cert) true (lkBoundaryPC P l) = true := by
    simp only [lkBoundaryPC, text_ok, hf, hw h.z]
  have hc : ∀ c ∈ l.chunks.zip l.hs,
      codeOk (tab m code cert) true (lkChunkPC P M c.1 c.2) = true := by
    rintro ⟨ins, w⟩ hz
    obtain ⟨h1, h2⟩ := List.of_mem_zip hz
    have h1 := h.chunks ins h1
    unfold lkChunkPC
    split
    · simp only [text_ok, hf]
    · rename_i es he
      have hv := out_theta (P := P) (h1 es (by rw [show ins = [es] from he]; simp)) namesOk_nil
      simp only [text_ok, hf, okL_code hv.2, hv.1, hw (h.hs w h2)]
    · have hi : okL (tab m code cert) true (inputsPC P ins) = true := by
        unfold inputsPC
        split
        · exact okL_shared h1 _
        · exact okL_inputList 0 h1 namesOk_nil
      simp only [productsPC, lkAt, text_ok, hf, hi, hw (h.hs w h2)]
  have ha : codeOk (tab m code cert) true (lkAccPC P l) = true := by
    have hs := out_emit (vOk_eval (hp := P.pow5) h.selector) namesOk_nil
    have ht := out_theta (P := P) h.table hs.2
    unfold lkAccPC
    cases hh : l.hs with
    | nil =>
        simp only [text_ok, hf, okL_code ht.2, ht.1, hs.1, hw h.z, hw h.zNext, hw h.m]
    | cons w ws =>
        have h1 := hw (h.hs w (by simp [hh]))
        have h2 : ∀ w ∈ ws, pOk (tab m code cert) true (w.loadPE P.dataBase) = true :=
          fun w hm => hw (h.hs w (by simp [hh, hm]))
        simp only [text_ok, hf, okL_code ht.2, ht.1, hs.1, hw h.z, hw h.zNext, hw h.m, h1]
        exact h2
  simp only [lookupPC, text_ok, hb, ha]
  exact hc

/-- **The lookup arguments.** -/
theorem okL_lookupBody (A : NativeAgree m P) {ls : List LookupPlan}
    (h : ∀ l ∈ ls, LookupOk (tab m code cert) l) :
    okL (tab m code cert) true (lookupBodyPC P ls) = true := by
  unfold lookupBodyPC
  split
  · rfl
  · simp only [lookupHeadPC, NativePlan.named, text_ok, A.l0, A.lLast, A.lBlind, A.beta, A.theta]
    exact fun l hl => codeOk_lookup (h l hl) _

end Midfall.Proofs.Coverage.Text
