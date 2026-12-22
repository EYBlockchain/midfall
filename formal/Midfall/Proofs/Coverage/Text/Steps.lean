import Midfall.Gen.Plan.Quotient.Parts
import Midfall.Proofs.Coverage.Text.Interpreter

/-!
# Midfall.Proofs.Coverage.Text.Steps: the compiler's straight-line code passes the text test

## Purpose
The quotient compiler writes some gates, the inputs of the lookups and the trash arguments as
straight-line code: a list of steps, each with a new variable. Their names and their numbers come
from the key, so this is the part of the text that depends most on the input. This file shows that
they pass the text test. Layer: coverage (SPEC §3).

## Main definitions
* `StepOk`: the test, on a step.
* `WordsOk`, `VOk`: the words of an expression are printed by their value, or by the name of a
  constant with that value.
* `OutOk`: good lines, and a good name for the result.
* `IdentOk`: the same for a gate's record.

## Main statements
* `codeOk_step`: a good step can be printed.
* `out_emit`, `out_compress`: the lines of a good expression, or of a list of them, are good.
* `identOk_gate`: the lines of a gate are good, also after some are fused into one call.

## Proof strategy
Induction on the expression. A name of a step is one of the names that the compiler makes: a column
with its rotation (`varOk_colVar`), or `var` and a number (`varOk_qVar`; no reserved word starts
with `var`). Fusing steps makes no name.

## Assumptions
None beyond the hypotheses.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Ir/Blocks/Quotient/Emit.lean`, `Midfall/Gen/Plan/Quotient/Gate.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Spec.Text Midfall.Gen.Quotient
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-! ### Names -/

/-- No word of Yul and no word of the reader starts with `var`. -/
theorem reserved_var {x : String} (h : isReserved x = true) :
    x.toList.take 3 ≠ ['v', 'a', 'r'] := by
  rw [isReserved, Bool.or_eq_true] at h
  rcases h with h | h
  · revert x; simp only [List.contains_iff_mem]; decide
  · unfold YulSemantics.EVM.parse at h
    split at h <;> first | decide | exact absurd h (by simp)

/-- The numbered variables of a gate's lines. -/
@[text_ok] theorem varOk_qVar (n : Nat) : varOk (qVar n) = true := by
  have ht : (qVar n).toList = 'v' :: 'a' :: 'r' :: Nat.toDigits 10 n := by
    rw [qVar, idxName, String.toList_append, toList_toString]; rfl
  have hd : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have ha : ∀ {q : Char → Bool}, q 'v' = true → q 'a' = true → q 'r' = true →
      (∀ c, c.isDigit = true → q c = true) → (qVar n).toList.all q = true := by
    intro q h1 h2 h3 h
    rw [ht]; simp only [List.all_cons, h1, h2, h3, Bool.true_and]
    exact List.all_eq_true.2 fun c hc => h c (hd c hc)
  have hr : isReserved (qVar n) = false := by
    cases h : isReserved (qVar n) with
    | false => rfl
    | true => exact absurd (by rw [ht]; rfl) (reserved_var h)
  have hb : ∀ s : String, s.toList.take 3 ≠ ['v', 'a', 'r'] → (qVar n == s) = false := by
    rintro s hs; rw [beq_eq_false_iff_ne]; rintro rfl; exact hs (by rw [ht]; rfl)
  have hi : solIdent (qVar n) = true := by
    simp only [solIdent, ht, Bool.and_eq_true]
    refine ⟨by decide, ?_⟩
    simp only [List.all_cons, show ∀ b, (Char.isAlpha 'a' || 'a' == '_' || 'a' == '$' ||
      b) = true from fun _ => rfl, show ∀ b, (Char.isAlpha 'r' || 'r' == '_' || 'r' == '$' ||
      b) = true from fun _ => rfl, Bool.true_and]
    exact List.all_eq_true.2 fun c hc => by simp [hd c hc]
  simp only [varOk, varWord, Bool.and_eq_true, Bool.or_eq_true, String.ofList_toList]
  refine ⟨⟨by rw [ht]; rfl, ha (by decide) (by decide) (by decide) fun c hc => ?_⟩, .inr ?_⟩
  · simp [Char.isAlphanum, hc]
  · simp only [nameOk, hi, hr, asmTable, List.lookup, hb "true" (by decide),
      hb "false" (by decide)]
    rfl

/-- The variable of a column's evaluation. -/
@[text_ok] theorem varOk_colVar (k : ColKind) (i : Nat) (rot : Int) :
    varOk (colVar k i rot) = true := by
  cases k <;> simp only [colVar, qCol] <;> repeat' split
  all_goals simp (maxDischargeDepth := 6) only [String.reduceAppend, text_ok]

/-! ### Steps -/

/-- **A good step**: its names can name variables, and a number written as a name is that
    constant's value. -/
def StepOk (T : Table) (s : QStep) : Prop :=
  varOk s.dst = true ∧ (∀ x ∈ s.reads, varOk x = true) ∧
    match s with
    | .const _ c f | .load _ c f => fmtOk T c f = true
    | _ => True

/-- A factor made of good names. -/
theorem pOk_arg {a : QArg} (h : ∀ x ∈ a.reads, varOk x = true) :
    pOk (tab m code cert X) true a.px = true := by
  cases a with
  | nm x => simp only [QArg.px, text_ok, h x (by simp [QArg.reads])]
  | prod x y => simp only [QArg.px, text_ok, h x (by simp [QArg.reads]),
      h y (by simp [QArg.reads])]

/-- A good step can be printed. `f` is the definition of `q_pow5`; only its name matters here. -/
theorem codeOk_step (D : Nat) {f : PFn} (hf : varOk f.name = true) {s : QStep}
    (h : StepOk (tab m code cert X) s) :
    codeOk (tab m code cert X) true (s.toPCode D f) = true := by
  obtain ⟨h1, h2, h3⟩ := h
  cases s with
  | const x c f => simp only [QStep.dst] at h1; simp only [QStep.toPCode, text_ok, h1, h3]
  | load x c f => simp only [QStep.dst] at h1; simp only [QStep.toPCode, text_ok, h1, h3]
  | add x a b =>
      simp only [QStep.dst] at h1
      simp only [QStep.toPCode, text_ok, h1, h2 a (by simp [QStep.reads]),
        h2 b (by simp [QStep.reads])]
  | mul x a b =>
      simp only [QStep.dst] at h1
      have := pOk_arg (m := m) (code := code) (cert := cert) (X := X) (a := a) fun x hx =>
        h2 x (by simp [QStep.reads, hx])
      simp only [QStep.toPCode, text_ok, h1, this, h2 b (by simp [QStep.reads])]
  | neg x a =>
      simp only [QStep.dst] at h1
      simp only [QStep.toPCode, text_ok, h1, h2 a (by simp [QStep.reads])]
  | pow5 x a =>
      simp only [QStep.dst] at h1
      simp only [QStep.toPCode, text_ok, h1, hf, h2 a (by simp [QStep.reads])]
  | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
      simp only [QStep.dst] at h1
      have ha : ∀ a ∈ [a1, a2, a3, a4, a5, a6], pOk (tab m code cert X) true a.px = true :=
        fun a ha => pOk_arg fun x hx => h2 x (List.mem_cons_of_mem _
          (List.mem_flatMap.2 ⟨a, ha, hx⟩))
      simp only [List.forall_mem_cons] at ha
      have hn : nameOk (tab m code cert X) (qLimb7PF w).name = true := by
        cases w <;> simp only [qLimb7PF, ite_true, Bool.false_eq_true, ite_false, text_ok]
      simp only [QStep.toPCode, text_ok, h1, h2 a0 (by simp [QStep.reads]), hn, ha]
  | fold x acc t e =>
      simp only [QStep.dst] at h1
      have ht := h2 t (by simp [QStep.reads])
      have he := h2 e (by simp [QStep.reads])
      cases acc with
      | none => simp only [QStep.toPCode, text_ok, h1, ht, he]
      | some a => simp only [QStep.toPCode, text_ok, h1, ht, he, h2 a (by simp [QStep.reads])]

/-- A list of good steps can be printed. -/
theorem okL_steps (D : Nat) {f : PFn} (hf : varOk f.name = true) {ss : List QStep}
    (h : ∀ s ∈ ss, StepOk (tab m code cert X) s) :
    okL (tab m code cert X) true (ss.map (QStep.toPCode D f)) = true :=
  (okL_map _ _).2 fun s hs => codeOk_step D hf (h s hs)

/-! ### The lines of an expression -/

variable {T : Table}

/-- The words of an expression are printed by their value, or by the name of a constant with that
    value. -/
def WordsOk (T : Table) : NExpr → Prop
  | .const _ | .selector _ => True
  | .col _ _ _ w => fmtOk T w.addr w.fmt = true
  | .neg a | .scaled a _ => WordsOk T a
  | .sum a b | .prod a b => WordsOk T a ∧ WordsOk T b
/-- The same after the simplifications, with the names of the variables. -/
def VOk (T : Table) : VExpr → Prop
  | .lit _ => True
  | .word x w => varOk x = true ∧ fmtOk T w.addr w.fmt = true
  | .neg a | .pow5 a => VOk T a
  | .add a b | .mul a b => VOk T a ∧ VOk T b
  | .mul3 a b c => VOk T a ∧ VOk T b ∧ VOk T c

/-- The words stay good when an expression gets its names. -/
theorem vOk_visit {e : NExpr} (h : WordsOk T e) : VOk T e.visit := by
  induction e with
  | const | selector => trivial
  | col k i rot w => exact ⟨varOk_colVar k i rot, h⟩
  | neg a ih => exact ih h
  | scaled a c ih => exact ⟨ih h, trivial⟩
  | sum a b iha ihb | prod a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- The factors of a product have the product's words. -/
theorem words_factors : ∀ {e : NExpr}, WordsOk T e → ∀ f ∈ e.factors, WordsOk T f
  | .prod a b, h, f, hf => by
      rcases List.mem_append.1 hf with hf | hf
      · exact words_factors h.1 f hf
      · exact words_factors h.2 f hf
  | .const _, h, f, hf | .selector _, h, f, hf | .col .., h, f, hf | .neg _, h, f, hf
  | .scaled _ _, h, f, hf | .sum _ _, h, f, hf => by
      rw [NExpr.factors, List.mem_singleton] at hf
      · exact hf ▸ h
      all_goals simp

/-- So has the base of a fifth power. -/
theorem words_pow5 {hp : Bool} {e b : NExpr} (h : WordsOk T e) (hb : e.pow5? hp = some b) :
    WordsOk T b := by
  unfold NExpr.pow5? at hb
  split at hb
  · unfold NExpr.pow5Base at hb
    split at hb
    · rename_i c bs hc
      split at hb
      · cases hb; exact words_factors h _ (by rw [hc]; simp)
      · cases hb
    · cases hb
  · cases hb

/-- The words stay good in an expression with no sum at its head. -/
theorem vOk_basic {hp : Bool} {e : NExpr} (h : WordsOk T e) : VOk T (e.basic hp) := by
  unfold NExpr.basic
  split
  · exact vOk_visit (e := _) (words_pow5 h ‹_›)
  · exact vOk_visit h

/-- The terms of a sum have the sum's words. -/
theorem words_terms : ∀ {e : NExpr} {k : Nat}, WordsOk T e → ∀ q ∈ (e.terms k).2, WordsOk T q.2
  | .const _, _, _, q, hq => by simp [NExpr.terms] at hq
  | .neg a, k, h, q, hq => words_terms (e := a) h q hq
  | .scaled a c, k, h, q, hq => words_terms (e := a) h q hq
  | .sum a b, k, h, q, hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact words_terms h.1 q hq
      · exact words_terms h.2 q hq
  | .selector _, _, h, q, hq | .col .., _, h, q, hq | .prod _ _, _, h, q, hq => by
      rw [NExpr.terms, List.mem_singleton] at hq
      · rw [hq]; exact h
      all_goals simp

/-- The words stay good in a term with its coefficient. -/
theorem vOk_scaled {hp : Bool} {e : NExpr} (h : WordsOk T e) (c : Nat) :
    VOk T (e.scaledTerm hp c) := by
  unfold NExpr.scaledTerm
  split
  · split
    · exact ⟨vOk_basic h.1, vOk_basic h.2⟩
    · exact ⟨vOk_basic h.1, vOk_basic h.2, trivial⟩
  · split
    · exact vOk_basic h
    · exact ⟨vOk_basic h, trivial⟩

/-- The words stay good in a sum of terms. -/
theorem vOk_foldl {hp : Bool} : ∀ {ts : List (Nat × NExpr)} {v : VExpr}, VOk T v →
    (∀ q ∈ ts, WordsOk T q.2) →
      VOk T (ts.foldl (fun acc t => .add acc (t.2.scaledTerm hp t.1)) v)
  | [], _, hv, _ => hv
  | t :: ts, v, hv, h => vOk_foldl (ts := ts) (v := .add v (t.2.scaledTerm hp t.1))
      ⟨hv, vOk_scaled (h t (by simp)) _⟩ fun q hq => h q (by simp [hq])

/-- **The words stay good in the simplified expression.** -/
theorem vOk_eval {hp : Bool} {e : NExpr} (h : WordsOk T e) : VOk T (e.eval hp) := by
  have ht : ∀ q ∈ (e.terms 1).2.filter (·.1 ≠ 0), WordsOk T q.2 := fun q hq =>
    words_terms h q (List.mem_filter.1 hq).1
  unfold NExpr.eval
  dsimp only
  split
  · exact vOk_basic h
  · unfold sumV
    split
    · trivial
    · rename_i t ts hts
      rw [hts] at ht
      refine vOk_foldl ?_ fun q hq => ht q (by simp [hq])
      split
      · exact vOk_scaled (ht t (by simp)) _
      · exact ⟨trivial, vOk_scaled (ht t (by simp)) _⟩

/-- All lines so far are good. -/
def NamesOk (T : Table) (n : Names) : Prop := ∀ s ∈ n.lines, StepOk T s
/-- A name for the value and the lines that compute it, all good. -/
def OutOk (T : Table) (o : String × Names) : Prop := varOk o.1 = true ∧ NamesOk T o.2

/-- No line yet. -/
theorem namesOk_nil : NamesOk T {} := fun _ h => by simp at h
/-- One good line more. -/
theorem names_add {n : Names} (hn : NamesOk T n) {s : QStep} (h : StepOk T s) (k : Nat) :
    NamesOk T { count := k, lines := n.lines ++ [s] } := fun t ht => by
  rcases List.mem_append.1 ht with ht | ht
  · exact hn t ht
  · exact List.mem_singleton.1 ht ▸ h

/-- A line with a new name. -/
theorem out_fresh {n : Names} (hn : NamesOk T n) {f : String → QStep}
    (h : ∀ x, varOk x = true → StepOk T (f x)) : OutOk T (n.fresh f) :=
  ⟨varOk_qVar _, names_add hn (h _ (varOk_qVar _)) _⟩

/-- A line with the name it asks for, with the name of an equal line, or with a new one. -/
theorem out_bind {n : Names} (hn : NamesOk T n) {f : String → QStep} {x : Option String}
    (h : ∀ x, varOk x = true → StepOk T (f x)) (hx : ∀ y, x = some y → varOk y = true) :
    OutOk T (n.bind f x) := by
  unfold Names.bind
  split
  · exact ⟨(hn _ (List.mem_of_find?_eq_some ‹_›)).1, hn⟩
  · split
    · exact ⟨hx _ rfl, names_add hn (h _ (hx _ rfl)) _⟩
    · exact out_fresh hn h

/-- **The lines of an expression are good.** -/
theorem out_emit : ∀ {v : VExpr} {n : Names}, VOk T v → NamesOk T n → OutOk T (v.emit n)
  | .lit c, n, _, hn => out_bind hn (fun x hx => ⟨hx, by simp [QStep.reads], rfl⟩) (by simp)
  | .word x w, n, h, hn => out_bind hn (fun x hx => ⟨hx, by simp [QStep.reads], h.2⟩)
      fun y hy => Option.some.inj hy ▸ h.1
  | .neg a, n, h, hn => by
      have ha := out_emit (v := a) h hn
      exact out_bind ha.2 (fun x hx => ⟨hx, by simp [QStep.reads, ha.1], trivial⟩) (by simp)
  | .pow5 a, n, h, hn => by
      have ha := out_emit (v := a) h hn
      exact out_bind ha.2 (fun x hx => ⟨hx, by simp [QStep.reads, ha.1], trivial⟩) (by simp)
  | .add a b, n, h, hn => by
      have ha := out_emit h.1 hn
      have hb := out_emit h.2 ha.2
      exact out_bind hb.2 (fun x hx => ⟨hx, by simp [QStep.reads, ha.1, hb.1], trivial⟩)
        (by simp)
  | .mul a b, n, h, hn => by
      have ha := out_emit h.1 hn
      have hb := out_emit h.2 ha.2
      exact out_bind hb.2 (fun x hx => ⟨hx, by simp [QStep.reads, QArg.reads, ha.1, hb.1],
        trivial⟩) (by simp)
  | .mul3 a b c, n, h, hn => by
      have ha := out_emit h.1 hn
      have hb := out_emit h.2.1 ha.2
      have hc := out_emit h.2.2 hb.2
      exact out_bind hc.2 (fun x hx => ⟨hx, by simp [QStep.reads, QArg.reads, ha.1, hb.1, hc.1],
        trivial⟩) (by simp)

/-- **The lines of a compressed list of expressions are good.** -/
theorem out_compress {hp : Bool} {ch : String} (hc : varOk ch = true) :
    ∀ {es : List NExpr} {acc : Option String} {n : Names}, (∀ e ∈ es, WordsOk T e) →
      (∀ y, acc = some y → varOk y = true) → NamesOk T n → OutOk T (compress hp ch es acc n)
  | [], some v, n, _, ha, hn => ⟨ha v rfl, hn⟩
  | [], none, n, _, _, hn => out_fresh hn fun x hx => ⟨hx, by simp [QStep.reads], rfl⟩
  | e :: es, acc, n, he, ha, hn => by
      have hv := out_emit (vOk_eval (hp := hp) (he e (by simp))) hn
      have hu := out_fresh (f := (.fold · acc ch ((e.eval hp).emit n).1)) hv.2 fun x hx =>
        ⟨hx, by
          intro y hy
          simp only [QStep.reads, List.mem_append, Option.mem_toList, List.mem_cons,
            List.not_mem_nil, or_false] at hy
          rcases hy with hy | rfl | rfl
          · exact ha y hy
          · exact hc
          · exact hv.1, trivial⟩
      rw [compress]
      exact out_compress hc (fun e' h' => he e' (by simp [h']))
        (fun y hy => Option.some.inj hy ▸ hu.1) hu.2

/-! ### The fused calls of a gate -/

/-- The steps already kept and those still to look at are good. -/
def SeenOk (T : Table) (s : Seen) : Prop :=
  (∀ t ∈ s.keep, StepOk T t) ∧ ∀ t ∈ s.rest, StepOk T t

/-- The names of a factor are good. -/
def ArgOk (a : QArg) : Prop := ∀ x ∈ a.reads, varOk x = true

/-- A product with a known constant: its name and its other factor are good. -/
theorem arg_mulBy {K : Known} {c : Nat} {s : QStep} {x : String} {a : QArg} (h : StepOk T s)
    (hm : mulBy K c s = some (x, a)) : varOk x = true ∧ ArgOk a := by
  obtain ⟨h1, h2, -⟩ := h
  unfold mulBy at hm
  split at hm
  · split at hm
    · cases hm; exact ⟨h1, fun y hy => h2 y (by simp_all [QStep.reads, QArg.reads])⟩
    · split at hm
      · cases hm; exact ⟨h1, fun y hy => h2 y (by simp_all [QStep.reads, QArg.reads])⟩
      · cases hm
  · split at hm
    · cases hm
      exact ⟨h1, fun y hy => h2 y (by simp_all [QStep.reads, QArg.reads]; tauto)⟩
    · cases hm
  · cases hm

/-- The next product with a coefficient, a few lines further on. -/
theorem seen_nextMul {c : Nat} : ∀ {n : Nat} {s s' : Seen} {x : String} {a : QArg}, SeenOk T s →
    nextMul c n s = some (x, a, s') → varOk x = true ∧ ArgOk a ∧ SeenOk T s'
  | 0, _, _, _, _, _, h => by simp [nextMul] at h
  | n + 1, s, s', x, a, hs, h => by
      unfold nextMul at h
      split at h
      · cases h
      · rename_i l ls hr
        have hl := hs.2 l (by rw [hr]; simp)
        have hls : ∀ t ∈ ls, StepOk T t := fun t ht => hs.2 t (by rw [hr]; simp [ht])
        split at h
        · cases h
          obtain ⟨hx, ha⟩ := arg_mulBy hl ‹_›
          exact ⟨hx, ha, hs.1, hls⟩
        · refine seen_nextMul (n := n) ⟨fun t ht => ?_, hls⟩ h
          rcases List.mem_append.1 ht with ht | ht
          · exact hs.1 t ht
          · exact List.mem_singleton.1 ht ▸ hl

/-- **A chain of products and sums**: all names in it are good. -/
theorem seen_chain : ∀ {cs : List Nat} {acc : Option String} {s s' : Seen} {x a0 : String}
    {as : List QArg}, SeenOk T s → chain cs acc s = some (x, a0, as, s') →
      varOk x = true ∧ varOk a0 = true ∧ (∀ a ∈ as, ArgOk a) ∧ SeenOk T s'
  | [], _, _, _, _, _, _, _, h => by simp [chain] at h
  | c :: cs, acc, s, s', x, a0, as, hs, h => by
      rw [chain] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨m, a, s₁, h1, h⟩ := h
      obtain ⟨-, ha, hs₁⟩ := seen_nextMul hs h1
      split at h
      · rename_i y l r ls hr
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨other, ho, _, -, h⟩ := h
        have hadd := hs₁.2 _ (by rw [hr]; exact List.mem_cons_self)
        have hs₂ : SeenOk T { s₁ with rest := ls } :=
          ⟨hs₁.1, fun t ht => hs₁.2 t (by rw [hr]; simp [ht])⟩
        have hother : varOk other = true := by
          unfold summand at ho
          split at ho
          · cases ho; exact hadd.2.1 _ (by simp [QStep.reads])
          · split at ho
            · cases ho; exact hadd.2.1 _ (by simp [QStep.reads])
            · cases ho
        split at h
        · cases h
          exact ⟨hadd.1, hother, by simpa using ha, hs₂⟩
        · simp only [Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨last, _, as', s₃, h3, h⟩ := h
          obtain ⟨hl, -, has, hs₃⟩ := seen_chain hs₂ h3
          cases h
          exact ⟨hl, hother, by simpa using ⟨ha, has⟩, hs₃⟩
      · cases h

/-- The chain as one call. -/
theorem seen_fuse {w : Bool} {K : Known} {ls : List QStep} {s : Seen}
    (h : ∀ t ∈ ls, StepOk T t) (hf : fuseChain w K ls = some s) : SeenOk T s := by
  unfold fuseChain at hf
  split at hf
  · rename_i x a0 a1 a2 a3 a4 a5 a6 s₁ hc
    obtain ⟨hx, h0, ha, hs⟩ := seen_chain ⟨by simp, h⟩ hc
    cases hf
    refine ⟨fun t ht => ?_, hs.2⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact hs.1 t ht
    · rw [List.mem_singleton.1 ht]
      refine ⟨hx, fun y hy => ?_, trivial⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h0
      · obtain ⟨a, ha', hy⟩ := List.mem_flatMap.1 hy
        exact ha a ha' y hy
  · cases hf

/-- **Fusing the calls keeps the lines good.** -/
theorem steps_fuse : ∀ (n : Nat) {K : Known} {ls : List QStep}, (∀ t ∈ ls, StepOk T t) →
    ∀ t ∈ fuseLimb7 n K ls, StepOk T t
  | 0, _, ls, h => by simpa only [fuseLimb7] using h
  | n + 1, _, [], h => by simp [fuseLimb7]
  | n + 1, K, l :: ls, h => by
      rw [fuseLimb7]
      split
      · rename_i s hs
        have : SeenOk T s := by
          cases h1 : fuseChain false K (l :: ls) with
          | some s' => rw [h1] at hs; cases hs; exact seen_fuse h h1
          | none => rw [h1] at hs; exact seen_fuse h hs
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact this.1 t ht
        · exact steps_fuse n this.2 t ht
      · intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact h _ (by simp)
        · exact steps_fuse n (fun u hu => h u (by simp [hu])) t ht

/-- A gate's record: good lines, and a good name for the result. -/
def IdentOk (T : Table) (i : QIdent) : Prop :=
  varOk i.res = true ∧ ∀ s ∈ i.steps, StepOk T s

/-- **The lines of a gate are good.** -/
theorem identOk_gate {e : NExpr} (h : WordsOk T e) (t : Target) (gap : Option Nat) :
    IdentOk T (gateIdent e t gap) := by
  have ho := out_emit (vOk_eval (hp := false) h) namesOk_nil
  exact ⟨ho.1, steps_fuse _ ho.2⟩

end Midfall.Proofs.Coverage.Text
