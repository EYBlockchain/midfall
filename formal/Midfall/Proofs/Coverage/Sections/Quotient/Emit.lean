import Midfall.Proofs.Coverage.Sections.Quotient.Steps
import Midfall.Proofs.Quotient.Lines
import Midfall.Proofs.Code

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Emit: the emitter's lines can be accepted

## Purpose
`steps_ok` accepts a list of steps that satisfies `StepsWf`. This file proves `StepsWf` of the lines
that the emitter makes from expressions: `VExpr.emit` and `compress`. Layer: coverage (SPEC §3).

## Main definitions
* `NamesFit cfg prog N`: `N` says which word a column's name stands for; every such word is a data
  word.
* `NamesWf`: the invariant of the lines printed so far.
* `Gave`: what one call of the emitter keeps and adds.

## Main statements
* `eval_words`: the tree of an expression reads the expression's words.
* `emit_wf`: **the lines of an expression can be accepted.**
* `compress_wf`: **so can the lines of a compressed list.**
* `mem_calls`: a helper that a step calls is among the functions its line calls.
* `StepsWf.sub`: the conditions, for the helpers that the lines call.

## Proof strategy
As in `Midfall.Proofs.Quotient.Names`, which proves the values: by induction on the tree, with an
invariant that says of each line that it binds a `varN` already counted, or loads the word its name
stands for. A new line has a new name: a `varN` is new by the counter; a column's name that is
already bound has the same line, which is then reused.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning).

## References
`Midfall/Ir/Blocks/Quotient/Emit.lean`; Rust `yul_emit.rs` 740-763, 872-1129.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-- The three optional helpers. -/
def optHelpers : List PFn := [qPow5PF, qLimb7PF false, qLimb7PF true]

/-! ### The names of the emitter -/

/-- A name `varN` is one of the emitter's. -/
theorem stepName_qVar (k : Nat) : stepName (qVar k) = true := by
  simp only [stepName, qVar, idxName, String.toList_append]
  rfl

open Midfall.Proofs.Quotient in
/-- A column's name is one of the emitter's. -/
theorem stepName_colVar (k : ColKind) (i : Nat) (rot : Int) : stepName (colVar k i rot) = true := by
  simp only [stepName, colVar_toList]
  cases k <;> rfl

section
variable (cfg : QCfg) (prog : List QInstr) (N : String → EvalWord → Prop)

/-- **`N x w`: the name `x` stands for the word `w`.** One name stands for one word, it is one of
    the emitter's but no `varN`, and the word is a data word. -/
structure NamesFit : Prop where
  /-- One word. -/
  one : ∀ {x w w'}, N x w → N x w' → w = w'
  /-- No `varN`. -/
  var : ∀ {x w}, N x w → ∀ k, x ≠ qVar k
  /-- A column's name. -/
  name : ∀ {x w}, N x w → stepName x = true
  /-- A data word. -/
  dat : ∀ {x w}, N x w → DataAt cfg prog w.addr

/-- **The invariant of the lines `n`** in a scope that has the names `b`: they satisfy `StepsWf`,
    and each binds a `varN` already counted or loads the word its name stands for. -/
structure NamesWf (b : List String) (n : Names) : Prop where
  /-- The lines can be accepted. -/
  wf : StepsWf cfg prog optHelpers b n.lines
  /-- The names they bind. -/
  shape : ∀ s ∈ n.lines, (∃ k < n.count, s.dst = qVar k) ∨
    ∃ w, N s.dst w ∧ s = .load s.dst w.addr w.fmt

/-- **What one call of the emitter does** to the lines `n`; `r` is the name it returns and the new
    lines: it keeps the invariant, only adds lines at the end, and the name can be read. -/
structure Gave (b : List String) (n : Names) (r : String × Names) : Prop where
  /-- The invariant. -/
  next : NamesWf cfg prog N b r.2
  /-- The old lines come first. -/
  pre : n.lines <+: r.2.lines
  /-- The name is bound. -/
  live : r.1 ∈ b ∨ r.1 ∈ r.2.lines.map QStep.dst

end

section
variable {cfg : QCfg} {prog : List QInstr} {N : String → EvalWord → Prop} {b : List String}
  {hs : List PFn}

/-- One more step at the end. -/
theorem StepsWf.snoc {s : QStep} : ∀ {ss : List QStep} {b : List String},
    StepsWf cfg prog hs b ss → stepName s.dst = true → s.dst ∉ b → s.dst ∉ ss.map QStep.dst →
    (∀ x ∈ s.reads, x ∈ b ∨ x ∈ ss.map QStep.dst) →
    (∀ x p f, s = .load x p f → DataAt cfg prog p) → (∀ f, s.helper = some f → f ∈ hs) →
    StepsWf cfg prog hs b (ss ++ [s])
  | [], _, _, h1, h2, _, h4, h5, h6 =>
      ⟨h1, h2, fun x hx => (h4 x hx).elim id (by simp), h5, h6, trivial⟩
  | t :: ss, b, ⟨a1, a2, a3, a4, a5, a6⟩, h1, h2, h3, h4, h5, h6 => by
      rw [List.map_cons, List.mem_cons, not_or] at h3
      refine ⟨a1, a2, a3, a4, a5, a6.snoc h1 (by simp [h2, h3.1]) h3.2 (fun x hx => ?_) h5 h6⟩
      have := h4 x hx
      simp only [List.map_cons, List.mem_cons] at this ⊢
      tauto

/-- **The conditions, for fewer helpers**: those that the steps call. -/
theorem StepsWf.sub {hs' : List PFn} : ∀ {ss : List QStep} {b : List String},
    StepsWf cfg prog hs b ss → (∀ s ∈ ss, ∀ f, s.helper = some f → f ∈ hs → f ∈ hs') →
    StepsWf cfg prog hs' b ss
  | [], _, _, _ => trivial
  | s :: _, _, ⟨a1, a2, a3, a4, a5, a6⟩, h =>
      ⟨a1, a2, a3, a4, fun f hf => h s List.mem_cons_self f hf (a5 f hf),
        a6.sub fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

/-- The steps' names are the emitter's. -/
theorem StepsWf.names : ∀ {ss : List QStep} {b : List String}, StepsWf cfg prog hs b ss →
    ∀ x ∈ ss.map QStep.dst, stepName x = true
  | [], _, _, _, h => by simp at h
  | s :: ss, _, ⟨a1, _, _, _, _, a6⟩, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact a1
      · exact a6.names x h

/-- The end of a list of steps, after its start `ss`. -/
theorem StepsWf.drop : ∀ {ss ts : List QStep} {b : List String}, StepsWf cfg prog hs b (ss ++ ts) →
    StepsWf cfg prog hs ((ss.map QStep.dst).reverse ++ b) ts
  | [], _, _, h => h
  | s :: ss, ts, b, ⟨_, _, _, _, _, a6⟩ => by
      have := a6.drop
      rwa [List.map_cons, List.reverse_cons, List.append_assoc]

open Midfall.Gen.Quotient in
/-- **A helper that a step calls is among the functions its line calls.** -/
theorem mem_calls {ss : List QStep} {s : QStep} (h : s ∈ ss) {f : PFn} (hf : s.helper = some f)
    (D : Nat) : f.name ∈ callsL (ss.map (QStep.toPCode D)) := by
  induction ss with
  | nil => simp at h
  | cons t ss ih =>
    simp only [List.map_cons, callsL, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · left; cases s <;> simp [QStep.helper] at hf <;> subst hf <;> simp [QStep.toPCode, callsP]
    · exact .inr (ih h)

/-! ### New lines -/

/-- No line yet. -/
theorem NamesWf.empty (b : List String) : NamesWf cfg prog N b {} := ⟨trivial, by simp⟩

/-- The next `varN` is new. -/
theorem NamesWf.fresh (H : NamesFit cfg prog N) {n : Names} (h : NamesWf cfg prog N b n) :
    qVar n.count ∉ n.lines.map QStep.dst := by
  intro hc
  obtain ⟨s, hs, he⟩ := List.mem_map.mp hc
  rcases h.shape s hs with ⟨k, hk, e⟩ | ⟨w, hw, -⟩
  · have : n.count = k := by
      have := he.symm.trans e
      simpa [qVar, idxName] using this
    omega
  · exact H.var hw n.count he

/-- **A line with a new `varN`** keeps the invariant. -/
theorem fresh_wf (H : NamesFit cfg prog N) (hb : ∀ x ∈ b, stepName x = false) {n : Names}
    (h : NamesWf cfg prog N b n) (f : String → QStep) (hd : ∀ x, (f x).dst = x)
    (hr : ∀ x, ∀ y ∈ (f x).reads, y ∈ b ∨ y ∈ n.lines.map QStep.dst)
    (hl : ∀ x y p g, f x = .load y p g → DataAt cfg prog p)
    (hh : ∀ x g, (f x).helper = some g → g ∈ optHelpers) :
    Gave cfg prog N b n (n.fresh f) := by
  refine ⟨⟨h.wf.snoc (by rw [hd]; exact stepName_qVar _) (fun hc => ?_)
    (by rw [hd]; exact h.fresh H) (hr _) (hl _) (hh _), fun s hs => ?_⟩,
    List.prefix_append _ _, .inr (by simp [Names.fresh, hd])⟩
  · rw [hd] at hc; have := hb _ hc; rw [stepName_qVar] at this; cases this
  · rcases List.mem_append.mp hs with hs | hs
    · rcases h.shape s hs with ⟨k, hk, e⟩ | hw
      · exact .inl ⟨k, Nat.lt_succ_of_lt hk, e⟩
      · exact .inr hw
    · rw [List.mem_singleton.mp hs]; exact .inl ⟨n.count, Nat.lt_succ_self _, hd _⟩

/-- **The variable of a value** (`Names.bind`): an old line with the same right-hand side, or a new
    line. A name `x` is only given to a load of the word it stands for. -/
theorem bind_wf (H : NamesFit cfg prog N) (hb : ∀ x ∈ b, stepName x = false) {n : Names}
    (h : NamesWf cfg prog N b n) (f : String → QStep) (x : Option String) (hd : ∀ x, (f x).dst = x)
    (hr : ∀ x, ∀ y ∈ (f x).reads, y ∈ b ∨ y ∈ n.lines.map QStep.dst)
    (hh : ∀ x g, (f x).helper = some g → g ∈ optHelpers)
    (hx : match x with
      | some y => ∃ w, N y w ∧ ∀ z, f z = .load z w.addr w.fmt
      | none => ∀ y z p g, f y ≠ .load z p g) :
    Gave cfg prog N b n (n.bind f x) := by
  -- Strategy: the three cases of `bind`. For a named load, a line that binds the name is the same
  -- load (`one`), and would have been found.
  unfold Names.bind
  split
  · next s hs =>
      exact ⟨h, List.prefix_refl _, .inr (List.mem_map_of_mem (List.mem_of_find?_eq_some hs))⟩
  · next hs =>
      cases x with
      | none => exact fresh_wf H hb h f hd hr (fun y z p g e => absurd e (hx y z p g)) hh
      | some y =>
          obtain ⟨w, hw, hf⟩ := hx
          have hn : y ∉ n.lines.map QStep.dst := by
            intro hl
            obtain ⟨s, hm, e⟩ := List.mem_map.mp hl
            rcases h.shape s hm with ⟨k, -, e'⟩ | ⟨w', hw', e'⟩
            · exact H.var hw k (e.symm.trans e')
            · rw [e] at hw' e'
              rw [H.one hw' hw, ← hf] at e'
              have hf' := List.find?_eq_none.mp hs s hm
              rw [decide_eq_true_eq, e] at hf'
              exact hf' e'
          refine ⟨⟨h.wf.snoc (by rw [hd]; exact H.name hw) (fun hc => ?_) (by rw [hd]; exact hn)
            (hr _) (fun z p g e => ?_) (hh _), fun s hs' => ?_⟩, List.prefix_append _ _,
            .inr (by simp [hd])⟩
          · rw [hd] at hc; have := hb _ hc; rw [H.name hw] at this; cases this
          · rw [hf] at e; cases e; exact H.dat hw
          · rcases List.mem_append.mp hs' with hs' | hs'
            · exact h.shape s hs'
            · rw [List.mem_singleton.mp hs']
              exact .inr ⟨w, by rw [hd]; exact hw, by rw [hd]; exact hf y⟩

/-! ### The emitter -/

/-- What could be read still can. -/
theorem Gave.keep {n : Names} {r : String × Names} (h : Gave cfg prog N b n r) {x : String}
    (hx : x ∈ b ∨ x ∈ n.lines.map QStep.dst) : x ∈ b ∨ x ∈ r.2.lines.map QStep.dst :=
  hx.imp_right fun hx => (h.pre.map _).subset hx

/-- One call after another. -/
theorem Gave.trans {n : Names} {r r' : String × Names} (h : Gave cfg prog N b n r)
    (h' : Gave cfg prog N b r.2 r') : Gave cfg prog N b n r' :=
  ⟨h'.next, h.pre.trans h'.pre, h'.live⟩

/-- **The lines of a tree keep the invariant**, and the name returned is bound. Hypotheses: `H`,
    names stand for data words; `hb`, the names bound outside are not the emitter's; `hv`, every
    word of the tree has the name that stands for it. -/
theorem emit_wf (H : NamesFit cfg prog N) (hb : ∀ x ∈ b, stepName x = false) (v : VExpr) :
    ∀ {n : Names}, NamesWf cfg prog N b n → v.Words N → Gave cfg prog N b n (v.emit n) := by
  induction v with
  | lit c =>
      intro n h _
      exact bind_wf H hb h (.const · c) none (fun _ => rfl) (by simp [QStep.reads])
        (by simp [QStep.helper]) (by simp)
  | word x w =>
      intro n h hv
      exact bind_wf H hb h (.load · w.addr w.fmt) (some x) (fun _ => rfl) (by simp [QStep.reads])
        (by simp [QStep.helper]) ⟨w, hv, fun _ => rfl⟩
  | neg a iha =>
      intro n h hv
      have A := iha h hv
      exact A.trans (bind_wf H hb A.next (.neg · (a.emit n).1) none (fun _ => rfl)
        (by simpa [QStep.reads, -List.mem_map] using A.live) (by simp [QStep.helper]) (by simp))
  | pow5 a iha =>
      intro n h hv
      have A := iha h hv
      exact A.trans (bind_wf H hb A.next (.pow5 · (a.emit n).1) none (fun _ => rfl)
        (by simpa [QStep.reads, -List.mem_map] using A.live)
        (by simp [QStep.helper, optHelpers]) (by simp))
  | add a b iha ihb =>
      intro n h hv
      have A := iha h hv.1
      have B := ihb A.next hv.2
      exact (A.trans B).trans (bind_wf H hb B.next (.add · (a.emit n).1 (b.emit (a.emit n).2).1)
        none (fun _ => rfl) (by simpa [QStep.reads, -List.mem_map] using ⟨B.keep A.live, B.live⟩)
        (by simp [QStep.helper]) (by simp))
  | mul a b iha ihb =>
      intro n h hv
      have A := iha h hv.1
      have B := ihb A.next hv.2
      exact (A.trans B).trans (bind_wf H hb B.next
        (.mul · (.nm (a.emit n).1) (b.emit (a.emit n).2).1) none (fun _ => rfl)
        (by simpa [QStep.reads, QArg.reads, -List.mem_map] using ⟨B.keep A.live, B.live⟩)
        (by simp [QStep.helper]) (by simp))
  | mul3 a b c iha ihb ihc =>
      intro n h hv
      have A := iha h hv.1
      have B := ihb A.next hv.2.1
      have C := ihc B.next hv.2.2
      exact ((A.trans B).trans C).trans (bind_wf H hb C.next
        (.mul · (.prod (a.emit n).1 (b.emit (a.emit n).2).1) (c.emit (b.emit (a.emit n).2).2).1)
        none (fun _ => rfl)
        (by simpa [QStep.reads, QArg.reads, -List.mem_map] using
          ⟨C.keep (B.keep A.live), C.keep B.live, C.live⟩)
        (by simp [QStep.helper]) (by simp))

/-- **The lines of a compressed list keep the invariant** (`compress`). `hc`: the challenge's name
    is bound; `ha`: so is the accumulator; `he`: the words of the expressions. -/
theorem compress_wf (H : NamesFit cfg prog N) (hb : ∀ x ∈ b, stepName x = false) (h5 : Bool)
    {ch : String} (hc : ch ∈ b) (es : List NExpr) : ∀ {acc : Option String} {n : Names},
      NamesWf cfg prog N b n → (∀ x, acc = some x → x ∈ b ∨ x ∈ n.lines.map QStep.dst) →
      (∀ e ∈ es, (e.eval h5).Words N) → Gave cfg prog N b n (compress h5 ch es acc n) := by
  induction es with
  | nil =>
      intro acc n h ha _
      cases acc with
      | some x => exact ⟨h, List.prefix_refl _, ha x rfl⟩
      | none =>
        exact fresh_wf H hb h (.const · 0 .dec) (fun _ => rfl) (by simp [QStep.reads]) (by simp)
          (by simp [QStep.helper])
  | cons e es ih =>
      intro acc n h ha he
      have A := emit_wf H hb (e.eval h5) h (he e List.mem_cons_self)
      have B := fresh_wf H hb A.next (.fold · acc ch ((e.eval h5).emit n).1) (fun _ => rfl)
        (fun _ y hy => by
          simp only [QStep.reads, List.mem_append, Option.mem_toList, List.mem_cons,
            List.not_mem_nil, or_false] at hy
          rcases hy with hy | rfl | rfl
          · exact A.keep (ha y hy)
          · exact .inl hc
          · exact A.live)
        (by simp) (by simp [QStep.helper])
      exact (A.trans B).trans (ih (acc := some _) B.next (fun x hx => by cases hx; exact B.live)
        fun t ht => he t (List.mem_cons_of_mem _ ht))

open Midfall.Proofs.Quotient Midfall.Halo2 Midfall.Assumptions in
/-- **The tree of an expression reads the expression's words**: when every query's word has the
    query's name. -/
theorem eval_words (h5 : Bool) {e : NExpr} (h : e.All fun k i rot w => N (colVar k i rot) w) :
    (e.eval h5).Words N := by
  have : e.All (Query N fun _ => 0) := by
    revert h
    induction e with
    | col k i rot w => intro h; exact ⟨h, show 0 < frMod by decide⟩
    | neg a ih => exact ih
    | scaled a c ih => exact fun h => ⟨ih h.1, h.2⟩
    | sum a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
    | prod a b iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
    | _ => exact id
  exact (eval_comp (p := r) rfl h5 this).words

end

end Midfall.Proofs.Coverage.Qvm
