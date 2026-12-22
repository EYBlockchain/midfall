import Midfall.Gen.Plan.Quotient.Gate

/-!
# Midfall.Proofs.Quotient.Names: every emitted name has the value of its expression

## Purpose
The emitter of the gates computed as Yul (`Midfall/Ir/Blocks/Quotient/Emit.lean`) works in two
halves: `NExpr.eval` says what is computed (a tree, `VExpr`), `VExpr.emit` gives every node of the
tree a name, and gives the same name to equal lines. This file is about the second half: after the
lines, the name returned has the word of the tree. No field is involved, only words. Layer: algebra
(SPEC §3), for the generator (§7.4).

## Main definitions
* `VExpr.den`: the word of a tree, computed directly.
* `VExpr.Words`: a property of every named memory word of a tree.
* `Naming`: when the names of memory words cannot be confused with each other, with the numbered
  names, or with the names bound outside.
* `Scope`: the invariant of the lines printed so far. `Ext`: later lines keep every value.

## Main statements
* `emit_spec`: **the name `emit` returns has the tree's word**, and the invariant holds again.
* `compress_spec`: the same for a list of expressions compressed by a challenge.

## Proof strategy
The lines are assignments that never assign a name twice, and that read only names assigned before.
So the value of each name is its line's value in the final environment (`Scope.val`), which is what
makes it right to reuse the name of an earlier equal line. One lemma adds a line (`Scope.snoc`), one
is about `bind` and one about `fresh`; the rest is an induction on the tree.

## Assumptions
None beyond the hypotheses of the theorems.

## Not covered
The step `limb7`, which the emitter never gives; the fusion that makes it is
`Midfall.Gen.Quotient.fuseLimb7`.

## References
SPEC §7.4; `Midfall/Ir/Blocks/Quotient/Steps.lean` (`stepsDen`, `semL_steps`: the printed code of
the steps computes `stepsDen`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm Midfall.Gen.Quotient

/-! ### The word of a tree -/

/-- **The word of a tree**, when memory holds the word `m a` at the address `a`: each node as the
    line printed for it computes it. -/
def _root_.Midfall.Ir.Qvm.VExpr.den (m : Nat → U256) : VExpr → U256
  | .lit c => BitVec.ofNat 256 c
  | .word _ w => m w.addr
  | .neg a => negR (a.den m)
  | .add a b => addR (a.den m) (b.den m)
  | .mul a b => mulR (a.den m) (b.den m)
  | .mul3 a b c => mulR (mulR (a.den m) (b.den m)) (c.den m)
  | .pow5 a => mulR (a.den m) (mulR (mulR (a.den m) (a.den m)) (mulR (a.den m) (a.den m)))

/-- `P x w` holds for every memory word `w` of the tree, `x` its name. -/
def _root_.Midfall.Ir.Qvm.VExpr.Words (P : String → EvalWord → Prop) : VExpr → Prop
  | .lit _ => True
  | .word x w => P x w
  | .neg a | .pow5 a => a.Words P
  | .add a b | .mul a b => a.Words P ∧ b.Words P
  | .mul3 a b c => a.Words P ∧ b.Words P ∧ c.Words P

/-- **The names cannot be confused.** `P x w`: the word `w` may be bound to the name `x`. `O`: the
    names bound outside that the lines may read, like `theta`. -/
structure Naming (P : String → EvalWord → Prop) (O : List String) : Prop where
  /-- A name stands for one word. -/
  one : ∀ {x w w'}, P x w → P x w' → w = w'
  /-- It is no `varN`. -/
  var : ∀ {x w}, P x w → ∀ k, x ≠ qVar k
  /-- It is not bound outside. -/
  out : ∀ {x w}, P x w → x ∉ O
  /-- No `varN` is bound outside. -/
  outVar : ∀ k, qVar k ∉ O

/-! ### Lists of steps -/

/-- The names some steps bind. -/
abbrev dsts (ls : List QStep) : List String := ls.map QStep.dst

/-- Steps one after the other. -/
theorem stepsDen_append (m : Nat → U256) (a b : List QStep) (E : String → U256) :
    stepsDen m (a ++ b) E = stepsDen m b (stepsDen m a E) := by
  induction a generalizing E with
  | nil => rfl
  | cons s a ih => simp only [List.cons_append, stepsDen, ih]

/-- An operand's value depends on the names it reads only. -/
theorem argDen_congr {E E' : String → U256} (a : QArg) (h : ∀ x ∈ a.reads, E x = E' x) :
    a.den E = a.den E' := by
  cases a <;> simp_all [QArg.reads, QArg.den]

/-- **A step's value depends on the names it reads only.** -/
theorem stepDen_congr (m : Nat → U256) {E E' : String → U256} (s : QStep)
    (h : ∀ x ∈ s.reads, E x = E' x) : s.den m E = s.den m E' := by
  cases s with
  | mul x a b =>
      simp only [QStep.reads, List.mem_append, List.mem_singleton] at h
      simp only [QStep.den, argDen_congr a fun x hx => h x (.inl hx), h b (.inr rfl)]
  | limb7 w x a0 a1 a2 a3 a4 a5 a6 =>
      simp only [QStep.den, h a0 (by simp [QStep.reads])]
      refine List.foldl_ext _ _ _ fun z t ht => ?_
      rw [argDen_congr t.2 fun x hx => h x ?_]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t.2, (List.of_mem_zip ht).2, hx⟩)
  | fold x acc t e =>
      cases acc <;> simp_all [QStep.reads, QStep.den]
  | _ => simp_all [QStep.reads, QStep.den]

/-! ### The invariant -/

section
variable {P : String → EvalWord → Prop} {O : List String} (m : Nat → U256) (E0 : String → U256)

/-- The values of the names after the lines of `n`. -/
abbrev valAfter (n : Names) : String → U256 := stepsDen m n.lines E0

/-- `x` may be read after the lines of `n`: bound outside, or by a line. -/
def Live (O : List String) (n : Names) (x : String) : Prop := x ∈ O ∨ x ∈ dsts n.lines

variable (P O) in
/-- **The invariant of the lines printed so far.** -/
structure Scope (n : Names) : Prop where
  /-- A line binds a `varN` already counted, or loads the word its name stands for. -/
  dst : ∀ s ∈ n.lines, (∃ k < n.count, s.dst = qVar k) ∨
    ∃ w, P s.dst w ∧ s = .load s.dst w.addr w.fmt
  /-- A line reads names that some line binds, or outer ones. -/
  reads : ∀ s ∈ n.lines, ∀ x ∈ s.reads, Live O n x
  /-- **A name has its line's value**, computed with the values all names have now. -/
  val : ∀ s ∈ n.lines, valAfter m E0 n s.dst = s.den m (valAfter m E0 n)

variable (O) in
/-- **`n'` comes after `n`**: what could be read still can, with the same value. -/
def Ext (n n' : Names) : Prop :=
  ∀ x, Live O n x → Live O n' x ∧ valAfter m E0 n' x = valAfter m E0 n x

variable {m E0}

/-- Lines come after themselves. -/
theorem Ext.refl (n : Names) : Ext O m E0 n n := fun _ h => ⟨h, rfl⟩

/-- `Ext` is transitive. -/
theorem Ext.trans {a b c : Names} (h : Ext O m E0 a b) (h' : Ext O m E0 b c) : Ext O m E0 a c :=
  fun x hx => ⟨(h' x (h x hx).1).1, ((h' x (h x hx).1).2).trans (h x hx).2⟩

/-- What the emitter's functions give: the invariant again, all older values kept, and a name that
    can be read and has the word `u`. -/
structure Gives (P : String → EvalWord → Prop) (O : List String) (m : Nat → U256)
    (E0 : String → U256) (n : Names) (r : String × Names) (u : U256) : Prop where
  /-- The invariant. -/
  scope : Scope P O m E0 r.2
  /-- Older values are kept. -/
  ext : Ext O m E0 n r.2
  /-- The name can be read. -/
  live : Live O r.2 r.1
  /-- Its value. -/
  val : valAfter m E0 r.2 r.1 = u

/-- **One more line.** `s` binds a name that nothing had, and reads names that can be read. -/
theorem Scope.snoc {n : Names} (h : Scope P O m E0 n) (s : QStep) (c : Nat) (hc : n.count ≤ c)
    (hd : (∃ k < c, s.dst = qVar k) ∨ ∃ w, P s.dst w ∧ s = .load s.dst w.addr w.fmt)
    (hr : ∀ x ∈ s.reads, Live O n x) (hn : ¬ Live O n s.dst) :
    Gives P O m E0 n (s.dst, { count := c, lines := n.lines ++ [s] })
      (s.den m (valAfter m E0 n)) := by
  -- Strategy: the new environment is the old one but at the new name, which no line reads.
  have hv : ∀ x, valAfter m E0 { count := c, lines := n.lines ++ [s] } x =
      if s.dst = x then s.den m (valAfter m E0 n) else valAfter m E0 n x := fun x => by
    simp only [valAfter, stepsDen_append, stepsDen]
  have hold : ∀ x, Live O n x → valAfter m E0 { count := c, lines := n.lines ++ [s] } x =
      valAfter m E0 n x := fun x hx => by
    rw [hv, ite_eq_right]; rintro rfl; exact hn hx
  have hl : ∀ x, Live O n x → Live O { count := c, lines := n.lines ++ [s] } x := by
    rintro x (hx | hx)
    · exact .inl hx
    · exact .inr (by simp only [dsts, List.map_append, List.mem_append]; exact .inl hx)
  refine ⟨⟨fun t ht => ?_, fun t ht x hx => ?_, fun t ht => ?_⟩, fun x hx => ⟨hl x hx, hold x hx⟩,
    .inr (by simp [dsts]), by rw [hv, ite_eq_left rfl]⟩
  · rcases List.mem_append.mp ht with ht | ht
    · rcases h.dst t ht with ⟨k, hk, e⟩ | hw
      · exact .inl ⟨k, Nat.lt_of_lt_of_le hk hc, e⟩
      · exact .inr hw
    · rw [List.mem_singleton.mp ht]; exact hd
  · rcases List.mem_append.mp ht with ht | ht
    · exact hl x (h.reads t ht x hx)
    · rw [List.mem_singleton.mp ht] at hx; exact hl x (hr x hx)
  · rcases List.mem_append.mp ht with ht | ht
    · rw [hold _ (.inr (List.mem_map_of_mem ht)), h.val t ht]
      exact stepDen_congr m t fun x hx => (hold x (h.reads t ht x hx)).symm
    · rw [List.mem_singleton.mp ht, hv, ite_eq_left rfl]
      exact stepDen_congr m s fun x hx => (hold x (hr x hx)).symm

/-- The next `varN` is new. -/
theorem Scope.fresh_name (N : Naming P O) {n : Names} (h : Scope P O m E0 n) :
    ¬ Live O n (qVar n.count) := by
  rintro (hx | hx)
  · exact N.outVar _ hx
  · obtain ⟨s, hs, e⟩ := List.mem_map.mp hx
    rcases h.dst s hs with ⟨k, hk, e'⟩ | ⟨w, hw, -⟩
    · exact absurd (Midfall.Ir.idxName_inj (e'.symm.trans e)) (by omega)
    · exact N.var hw _ e

/-- **A line with a new `varN`.** `f` is the line, given its name; `hu`: its word does not depend
    on the name. -/
theorem fresh_spec (N : Naming P O) {n : Names} (h : Scope P O m E0 n) (f : String → QStep)
    (hd : ∀ x, (f x).dst = x) {u : U256} (hr : ∀ x, ∀ y ∈ (f x).reads, Live O n y)
    (hu : ∀ x, (f x).den m (valAfter m E0 n) = u) : Gives P O m E0 n (n.fresh f) u := by
  have := h.snoc (f (qVar n.count)) (n.count + 1) (Nat.le_succ _)
    (.inl ⟨n.count, Nat.lt_succ_self _, hd _⟩) (hr _) (by rw [hd]; exact h.fresh_name N)
  rwa [hu, hd] at this

/-- **A value and its name.** As `fresh_spec`; with a name given (`hx`), `f` is the load of the word
    the name stands for. An earlier equal line has the same value, because a name keeps its value;
    without one, the given name is new, because it stands for one word. -/
theorem bind_spec (N : Naming P O) {n : Names} (h : Scope P O m E0 n) (f : String → QStep)
    (x : Option String) (hd : ∀ x, (f x).dst = x) {u : U256}
    (hr : ∀ x, ∀ y ∈ (f x).reads, Live O n y) (hu : ∀ x, (f x).den m (valAfter m E0 n) = u)
    (hx : ∀ y, x = some y → ∃ w, P y w ∧ ∀ z, f z = .load z w.addr w.fmt) :
    Gives P O m E0 n (n.bind f x) u := by
  unfold Names.bind
  split
  · next s hs =>
      have hm := List.mem_of_find?_eq_some hs
      have he : s = f s.dst := by simpa using List.find?_some hs
      refine ⟨h, Ext.refl n, .inr (List.mem_map_of_mem hm), ?_⟩
      rw [h.val s hm, he]; exact hu _
  · next hs =>
      split
      · next y =>
          obtain ⟨w, hw, hf⟩ := hx y rfl
          have hn : ¬ Live O n (f y).dst := by
            rw [hd]
            rintro (ho | hl)
            · exact N.out hw ho
            · obtain ⟨s, hm, e⟩ := List.mem_map.mp hl
              rcases h.dst s hm with ⟨k, -, e'⟩ | ⟨w', hw', e'⟩
              · exact N.var hw k (e.symm.trans e')
              · rw [e] at hw' e'
                rw [N.one hw' hw, ← hf] at e'
                have hf' := List.find?_eq_none.mp hs s hm
                rw [decide_eq_true_eq, e] at hf'
                exact hf' e'
          have := h.snoc (f y) n.count (Nat.le_refl _)
            (.inr ⟨w, by rw [hd]; exact hw, by rw [hd]; exact hf y⟩) (hr _) hn
          rwa [hu, hd] at this
      · exact fresh_spec N h f hd hr hu

/-! ### The emitter -/

/-- **The name of a tree has the tree's word.**

    In words: after lines that satisfy the invariant, the emitter's lines for the tree `v` satisfy
    it too, keep the value of every name bound before, and give the returned name the word of `v`.

    Hypotheses: `N`, the names cannot be confused; `hv`, every memory word of the tree has the name
    that stands for it. The empty scope satisfies the invariant (`Scope.empty`).

    What it does not say: anything about the field; which lines are shared.

    Used by `compress_spec` and by the theorems on gates (`Midfall.Proofs.Quotient.Lines`). -/
theorem emit_spec (N : Naming P O) (v : VExpr) : ∀ {n : Names}, Scope P O m E0 n → v.Words P →
    Gives P O m E0 n (v.emit n) (v.den m) := by
  induction v with
  | lit c =>
      intro n h _
      exact bind_spec N h (.const · c) none (fun _ => rfl) (by simp [QStep.reads]) (fun _ => rfl)
        (by simp)
  | word x w =>
      intro n h hv
      exact bind_spec N h (.load · w.addr w.fmt) (some x) (fun _ => rfl) (by simp [QStep.reads])
        (fun _ => rfl) fun y hy => ⟨w, by cases hy; exact hv, fun _ => rfl⟩
  | neg a iha =>
      intro n h hv
      have A := iha h hv
      have B := bind_spec N A.scope (.neg · (a.emit n).1) none (fun _ => rfl)
        (u := (VExpr.neg a).den m) (by simpa [QStep.reads] using A.live)
        (fun _ => by simp only [QStep.den, A.val, VExpr.den]) (by simp)
      exact ⟨B.scope, A.ext.trans B.ext, B.live, B.val⟩
  | pow5 a iha =>
      intro n h hv
      have A := iha h hv
      have B := bind_spec N A.scope (.pow5 · (a.emit n).1) none (fun _ => rfl)
        (u := (VExpr.pow5 a).den m) (by simpa [QStep.reads] using A.live)
        (fun _ => by simp only [QStep.den, A.val, VExpr.den]) (by simp)
      exact ⟨B.scope, A.ext.trans B.ext, B.live, B.val⟩
  | add a b iha ihb =>
      intro n h hv
      have A := iha h hv.1
      have B := ihb A.scope hv.2
      have hA := B.ext _ A.live
      have D := bind_spec N B.scope (.add · (a.emit n).1 (b.emit (a.emit n).2).1) none
        (fun _ => rfl) (u := (VExpr.add a b).den m)
        (by simpa [QStep.reads] using ⟨hA.1, B.live⟩)
        (fun _ => by simp only [QStep.den, hA.2, A.val, B.val, VExpr.den]) (by simp)
      exact ⟨D.scope, (A.ext.trans B.ext).trans D.ext, D.live, D.val⟩
  | mul a b iha ihb =>
      intro n h hv
      have A := iha h hv.1
      have B := ihb A.scope hv.2
      have hA := B.ext _ A.live
      have D := bind_spec N B.scope (.mul · (.nm (a.emit n).1) (b.emit (a.emit n).2).1) none
        (fun _ => rfl) (u := (VExpr.mul a b).den m)
        (by simpa [QStep.reads, QArg.reads] using ⟨hA.1, B.live⟩)
        (fun _ => by simp only [QStep.den, QArg.den, hA.2, A.val, B.val, VExpr.den]) (by simp)
      exact ⟨D.scope, (A.ext.trans B.ext).trans D.ext, D.live, D.val⟩
  | mul3 a b c iha ihb ihc =>
      intro n h hv
      have A := iha h hv.1
      have B := ihb A.scope hv.2.1
      have C := ihc B.scope hv.2.2
      have hA := (B.ext.trans C.ext) _ A.live
      have hB := C.ext _ B.live
      have D := bind_spec N C.scope (.mul · (.prod (a.emit n).1 (b.emit (a.emit n).2).1)
          (c.emit (b.emit (a.emit n).2).2).1) none (fun _ => rfl) (u := (VExpr.mul3 a b c).den m)
        (by simpa [QStep.reads, QArg.reads] using ⟨hA.1, hB.1, C.live⟩)
        (fun _ => by
          simp only [QStep.den, QArg.den, hA.2, hB.2, A.val, B.val, C.val, VExpr.den]) (by simp)
      exact ⟨D.scope, ((A.ext.trans B.ext).trans C.ext).trans D.ext, D.live, D.val⟩

/-- No lines yet: the invariant holds. -/
theorem Scope.empty : Scope P O m E0 {} := ⟨by simp, by simp, by simp⟩

/-- **The compressed value of a list of expressions.**

    In words: `compress` binds, for each expression `e` of the list, `acc := acc · ch + e`, starting
    from `acc` (from 0 when there is none); the name it returns has the resulting word, `foldl` over
    the words of the expressions' trees.

    Hypotheses: `N`, `h` as in `emit_spec`; `hc`: the challenge's variable is bound outside or
    before; `ha`: so is the accumulator, whose word is `a`; `he`: as `hv` there, for every
    expression.

    Used by: no theorem yet; meant for the lookup's inputs and the trash block. -/
theorem compress_spec (N : Naming P O) (h5 : Bool) (ch : String) (es : List NExpr) :
    ∀ {acc : Option String} {n : Names} {a : U256}, Scope P O m E0 n → Live O n ch →
      (∀ x, acc = some x → Live O n x ∧ valAfter m E0 n x = a) → (acc = none → a = 0) →
      (∀ e ∈ es, (e.eval h5).Words P) →
      Gives P O m E0 n (compress h5 ch es acc n)
        (es.foldl (fun z e => addR (mulR z (valAfter m E0 n ch)) ((e.eval h5).den m)) a) := by
  induction es with
  | nil =>
      intro acc n a h _ ha h0 _
      cases acc with
      | some x => exact ⟨h, Ext.refl n, (ha x rfl).1, (ha x rfl).2⟩
      | none =>
          exact fresh_spec N h (.const · 0 .dec) (fun _ => rfl) (by simp [QStep.reads])
            (fun _ => by rw [h0 rfl]; rfl)
  | cons e es ih =>
      intro acc n a h hc ha h0 he
      have A := emit_spec N (e.eval h5) h (he e (by simp))
      have hc' := A.ext _ hc
      have B := fresh_spec N A.scope (.fold · acc ch ((e.eval h5).emit n).1) (fun _ => rfl)
        (u := addR (mulR a (valAfter m E0 n ch)) ((e.eval h5).den m))
        (fun _ y hy => by
          simp only [QStep.reads, List.mem_append, Option.mem_toList, List.mem_cons,
            List.not_mem_nil, or_false] at hy
          rcases hy with hy | rfl | rfl
          · exact (A.ext _ (ha y hy).1).1
          · exact hc'.1
          · exact A.live)
        (fun _ => by
          cases acc with
          | none => simp only [QStep.den, hc'.2, A.val, h0 rfl]
          | some x => simp only [QStep.den, hc'.2, A.val, (A.ext _ (ha x rfl).1).2, (ha x rfl).2])
      have hc'' := B.ext _ hc'.1
      have D := ih (acc := some _) B.scope hc''.1 (fun x hx => by cases hx; exact ⟨B.live, B.val⟩)
        (by simp) fun t ht => he t (by simp [ht])
      refine ⟨D.scope, (A.ext.trans B.ext).trans D.ext, D.live, ?_⟩
      simp only [compress, List.foldl_cons]
      rw [D.val, hc''.2, hc'.2]

end

end Midfall.Proofs.Quotient
