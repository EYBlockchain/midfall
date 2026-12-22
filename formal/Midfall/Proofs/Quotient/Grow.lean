import Midfall.Gen.Plan.Quotient.Compilable
import Midfall.Proofs.Quotient.Takes

/-!
# Midfall.Proofs.Quotient.Grow: the emission from a larger table of constants

## Purpose
The condition for success (`compilable`) looks at each gate alone, from the empty table of
constants; in the program a gate starts with the table of the gates before it. This file compares
the two runs of the emission. Layer: `Proofs`.

## Main definitions
* `Like`: two instructions differ in the positions of constants at most.
* `Follows`: an emitter only adds constants, and does the same from a larger table.

## Main statements
* `emitC_follows`: when `emitC` succeeds from `S`, it succeeds from every larger table `T` with like
  code, unless the constants of `T` and of the code are together more than 256.

## Proof strategy
`Follows` passes through `seqC`. Where the code depends on a test of the table (`wholeI`, `splitC`,
`addedOf`), there is one lemma: the test from `T` has the result of the test from `S`, or the code
needs a constant that makes `T` full.

## Assumptions
None.

## References
`Midfall/Gen/Plan/Quotient/Fuse.lean`, `Midfall/Gen/Plan/Quotient/Compilable.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 (frWord)
open Midfall.Ir.Qvm Midfall.Gen.Quotient

section
variable {p : ℕ}

/-! ### Instructions -/

/-- **The instructions differ in the positions of constants at most**: what the end of the compiler
    asks of them is the same. -/
structure Like (i j : CInstr) : Prop where
  /-- Whether they are proved. -/
  proved : i.proved = j.proved
  /-- Whether they are added scaled words. -/
  lin : (asLin i).isSome = (asLin j).isSome
  /-- Whether they are added scaled products. -/
  prod : (asProd i).isSome = (asProd j).isSome

/-- The same instruction. -/
theorem Like.refl (i : CInstr) : Like i i := ⟨rfl, rfl, rfl⟩

/-- The instructions of a limb block are like. -/
theorem blockI_like {b : Block p} {S T : List U256} {x y : CInstr × List U256}
    (hx : blockI S b = some x) (hy : blockI T b = some y) : Like x.1 y.1 := by
  cases b <;> simp only [blockI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx hy <;>
    obtain ⟨_, _, hx⟩ := hx <;> obtain ⟨_, _, hy⟩ := hy <;> cases hx <;> cases hy <;>
    exact ⟨rfl, rfl, rfl⟩

/-- A list of choices has one result for each operand. -/
theorem slotsAll_length {α β : Type} {f : α → List U256 → Option (β × List U256)} : ∀ {as : List α}
    {T : List U256} {x : List β × List U256}, slotsAll f as T = some x →
    x.1.length = as.length := by
  intro as
  induction as with
  | nil => intro T x h; cases h; rfl
  | cons a as ih =>
    intro T x h
    simp only [slotsAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, h2, h⟩ := h
    cases h
    simp [ih h2]

/-- The instructions `modarith7` for the same operands are like. -/
theorem fusedI_like {m : Fused p} {S T : List U256} {x y : CInstr × List U256}
    (hx : fusedI S m = some x) (hy : fusedI T m = some y) : Like x.1 y.1 := by
  have h : ∀ {S : List U256} {x : CInstr × List U256}, fusedI S m = some x →
      ∃ k : MA7, x.1 = .base (.modarith7 k) ∧ k.pairs.length = m.pairs.length := by
    intro S x h
    simp only [fusedI, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, h4, _, _, _, _, h⟩ := h
    cases h
    exact ⟨_, rfl, slotsAll_length h4⟩
  obtain ⟨k, e, h1⟩ := h hx
  obtain ⟨k', e', h2⟩ := h hy
  have h3 : k.proved = k'.proved := by
    rw [Bool.eq_iff_iff, MA7.proved, MA7.proved, List.isEmpty_iff_length_eq_zero,
      List.isEmpty_iff_length_eq_zero, h1, h2]
  rw [e, e']
  exact ⟨by simp only [CInstr.proved, refusal, h3, CInstr.toQ, Option.isSome_some], rfl, rfl⟩

/-! ### Emitters -/

/-- **The emitter does the same from a larger table**: whenever it succeeds from `S`, its table
    grows, and from a larger table `T` it succeeds with like code and the same new constants, unless
    `T` and the constants of the code are together more than 256. -/
structure Follows (E : CEmitter) : Prop where
  /-- The table only grows. -/
  grow : ∀ ⦃S c S'⦄, E S = .ok (c, S') → S ⊆ S'
  /-- The same from a larger table. -/
  follow : ∀ ⦃S T⦄, Below S T → ∀ ⦃c S'⦄, E S = .ok (c, S') → ¬ Full T S' →
    ∃ c' T', E T = .ok (c', T') ∧ List.Forall₂ Like c c' ∧ Grown T S' T'

/-- One piece after another. -/
theorem Follows.seq {E F : CEmitter} (h : Follows E) (h' : Follows F) : Follows (seqC E F) := by
  refine ⟨fun S c S' e => ?_, fun S T hST c S' e hf => ?_⟩
  all_goals
    obtain ⟨⟨c1, S1⟩, e1, e⟩ := bind_ok e
    obtain ⟨⟨c2, S2⟩, e2, e⟩ := bind_ok e
    cases e
  · exact List.Subset.trans (h.grow e1) (h'.grow e2)
  · have hs := h'.grow e2
    obtain ⟨d1, T1, a1, l1, g1⟩ := h.follow hST e1 fun hf' => hf (hf'.right hs)
    obtain ⟨d2, T2, a2, l2, g2⟩ := h'.follow g1.below e2 fun hf' => hf (hf'.mono (g1.from hs))
    exact ⟨d1 ++ d2, T2, by rw [seqC, a1]; dsimp only [bind, Except.bind]; rw [a2],
      List.rel_append l1 l2, g1.trans g2 hs⟩

/-- One instruction. -/
theorem Follows.one (i : CInstr) : Follows (oneC i) :=
  ⟨fun S c S' e => by cases e; exact List.Subset.refl _, fun S T h c S' e _ => by
    cases e; exact ⟨[i], T, rfl, .cons (.refl i) .nil, h, List.subset_append_left _ _⟩⟩

/-- An error. -/
theorem Follows.error (e : CError) : Follows fun _ => .error e where
  grow _ _ _ h := by cases h
  follow _ _ _ _ _ h := by cases h

/-- **One instruction with a constant**, at any position. -/
theorem Follows.const {w : U256} {f : Nat → CInstr}
    (hf : ∀ c c', c ≤ 255 → c' ≤ 255 → Like (f c) (f c')) :
    Follows (fun T => do let (c, T) ← liftQ (slot T w); .ok ([f c], T)) := by
  have h0 : ∀ {S : List U256} {c : List CInstr} {S' : List U256},
      (fun T => do let (c, T) ← liftQ (slot T w); .ok ([f c], T) : CEmitter) S = .ok (c, S') →
      ∃ k, slot S w = .ok (k, S') ∧ c = [f k] := by
    intro S c S' e
    obtain ⟨⟨k, S1⟩, e1, e⟩ := bind_ok e
    cases e
    unfold liftQ Except.mapError at e1
    split at e1 <;> cases e1
    next e1 => exact ⟨k, e1, rfl⟩
  refine ⟨fun S c S' e => ?_, fun S T h c S' e hF => ?_⟩
  · obtain ⟨k, e, -⟩ := h0 e
    exact (slot_correct e).2.subset
  · obtain ⟨k, e1, hc⟩ := h0 e
    subst hc
    obtain ⟨-, k', T', e', ⟨h2, h3, hG⟩ | ⟨-, hf⟩⟩ := slot_both h e1
    · exact ⟨[f k'], T', by rw [e']; rfl, .cons (hf _ _ h2 h3) .nil, hG⟩
    · exact absurd hf hF

/-- **One instruction made by a choice**, and an error when the choice fails. -/
theorem Takes8.follows {β : Type} {g : List U256 → Option (β × List U256)} (h : Takes8 g g)
    {f : β → CInstr} {E : CEmitter} (h0 : ∀ T, g T = none → ∃ e, E T = .error e)
    (h1 : ∀ T x, g T = some x → E T = .ok ([f x.1], x.2))
    (hf : ∀ S T x y, g S = some x → g T = some y → Like (f x.1) (f y.1)) : Follows E := by
  have h2 : ∀ {S : List U256} {c : List CInstr} {S' : List U256}, E S = .ok (c, S') →
      ∃ b, g S = some (b, S') ∧ c = [f b] := by
    intro S c S' e
    cases hg : g S with
    | none => obtain ⟨_, h⟩ := h0 S hg; rw [h] at e; cases e
    | some x => rw [h1 S x hg] at e; cases e; exact ⟨x.1, rfl, rfl⟩
  refine ⟨fun S c S' e => ?_, fun S T hST c S' e hF => ?_⟩
  · obtain ⟨b, hg, -⟩ := h2 e
    exact h.grow _ _ hg
  · obtain ⟨b, hg, hc⟩ := h2 e
    subst hc
    have h3 := h.agree S T hST
    rw [hg] at h3
    generalize hr : g T = r at h3
    cases h3 with
    | full hf => exact absurd hf hF
    | @some _ y hG => exact ⟨[f y.1], y.2, h1 T y hr, .cons (hf _ _ _ _ hg hr) .nil, hG⟩

/-! ### The emission -/

/-- A block is pushed. -/
theorem blockC_follows (b : Block p) : Follows (blockC b) :=
  (blockI_takes b).follows (f := id) (fun T h => ⟨_, by rw [blockC, h]⟩)
    (fun T x h => by rw [blockC, h]; rfl) fun _ _ _ _ => blockI_like

/-- A memory word is pushed. -/
theorem pushMemC_follows (m : QMem) : Follows (pushMemC m) := by
  unfold pushMemC
  split
  · split
    · exact .one _
    · split
      · exact .one _
      · exact .error _
  · exact .one _

/-- An operand that needs no push. -/
theorem leafC_follows {o : QOp} {e : QExpr (Fr p)} {E : CEmitter} (h : leafC o e = some E) :
    Follows E := by
  unfold leafC at h
  split at h <;> cases h
  · refine .const fun c c' h h' => ?_
    cases o <;> simp only [QOp.constI, h, h', ite_true] <;> exact ⟨rfl, rfl, rfl⟩
  · split
    · exact .one _
    · exact (pushMemC_follows _).seq (.one _)
  · exact (pushMemC_follows _).seq (.one _)

/-- A sum or product. -/
theorem binC_follows (o : QOp) {ea eb : CEmitter} (a b : QExpr (Fr p)) (ha : Follows ea)
    (hb : Follows eb) : Follows (binC o ea eb a b) := by
  unfold binC
  split
  · next h => exact ha.seq (leafC_follows h)
  · next h => exact hb.seq (leafC_follows h)
  · exact (ha.seq hb).seq (.one _)

/-- The code of an added product. -/
theorem added_follows (x : Added p) : Follows x.code := by
  cases x with
  | prodConst l r c =>
    exact (slot8_takes (frWord c)).follows (f := .addProdConst l r)
      (fun T h => ⟨.constSlot, by simp only [Added.code, h]⟩)
      (fun T x h => by simp only [Added.code, h]) fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | constMem q c =>
    exact (slot8_takes (frWord c)).follows (f := fun i => .base (.addConstMem q i))
      (fun T h => ⟨.constSlot, by simp only [Added.code, h]⟩)
      (fun T x h => by simp only [Added.code, h]) fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩
  | prod l r => exact .one _

/-- **The test for an added product**: when it succeeds from the smaller table only, the code needs
    a constant that makes the larger table full. -/
theorem addedOf_follows (e : QExpr (Fr p)) {S T : List U256} (hST : Below S T) :
    (addedOf S e = none → addedOf T e = none) ∧ ∀ x, addedOf S e = some x →
      (addedOf T e = some x ∨ ∀ S1 c S', S ⊆ S1 → x.code S1 = .ok (c, S') → Full T S') := by
  -- Strategy: in the two forms with a constant, the test and the code take the same constant.
  have key : ∀ (x : Added p) (w : U256), (∀ T c T', x.code T = .ok (c, T') →
        ∃ i, slot8 T w = some (i, T')) →
      ((if (slot8 S w).isSome then some x else none) = none →
        (if (slot8 T w).isSome then some x else none) = none) ∧
      ∀ y, (if (slot8 S w).isSome then some x else none) = some y →
        ((if (slot8 T w).isSome then some x else none) = some y ∨
          ∀ S1 c S', S ⊆ S1 → y.code S1 = .ok (c, S') → Full T S') := by
    intro x w hx
    have h1 := (slot8_takes w).agree S T hST
    generalize hr : slot8 S w = r at h1 ⊢
    generalize slot8 T w = r' at h1 ⊢
    cases h1 with
    | none => exact ⟨fun _ => rfl, fun y h => by cases h⟩
    | @full z hz =>
      refine ⟨fun h => (by cases h), fun y h => .inr fun S1 c S' hs h' => ?_⟩
      cases h
      obtain ⟨i, h2⟩ := hx _ _ _ h'
      exact hz.right ((slot8_takes w).mono _ _ _ _ hs hr h2)
    | some hG => exact ⟨fun h => (by cases h), fun y h => .inl h⟩
  unfold addedOf
  split
  · next c l r _ =>
    refine key (.prodConst l r c) (frWord c) fun T d T' h => ?_
    simp only [Added.code] at h
    split at h <;> cases h
    next h => exact ⟨_, h⟩
  · next c q _ =>
    refine key (.constMem q c) (frWord c) fun T d T' h => ?_
    simp only [Added.code] at h
    split at h <;> cases h
    next h => exact ⟨_, h⟩
  · exact ⟨fun h => (by cases h), fun y h => .inl h⟩
  · exact ⟨fun _ => rfl, fun y h => (by cases h)⟩

/-- **One block and the rest**: as for an added product. -/
theorem splitC_follows (e : QExpr (Fr p)) {S T : List U256} (hST : Below S T) :
    (splitC S e = none → splitC T e = none) ∧ ∀ b r, splitC S e = some (b, r) →
      (splitC T e = some (b, r) ∨ ∀ S1 c S', S ⊆ S1 → blockC b S1 = .ok (c, S') → Full T S') := by
  unfold splitC
  cases splitBlock e with
  | none => exact ⟨fun _ => rfl, fun b r h => by cases h⟩
  | some x =>
    simp only [Option.filter_some]
    have h1 := (blockI_takes x.1).agree S T hST
    generalize hr : blockI S x.1 = r at h1 ⊢
    generalize blockI T x.1 = r' at h1 ⊢
    cases h1 with
    | none => exact ⟨fun _ => rfl, fun b r h => by cases h⟩
    | @full z hz =>
      refine ⟨fun h => (by cases h), fun b r h => ?_⟩
      cases h
      refine .inr fun S1 c S' hs h => ?_
      unfold blockC at h
      split at h <;> cases h
      next h => exact hz.right ((blockI_takes _).mono _ _ _ _ hs hr h)
    | some hG => exact ⟨fun h => (by cases h), fun b r h => by cases h; exact .inl rfl⟩

/-- **One fused instruction for the whole expression.** -/
theorem wholeI_follows (e : QExpr (Fr p)) :
    (∀ S x, wholeI S e = some x → S ⊆ x.2) ∧ ∀ S T, Below S T →
      (wholeI S e = none → wholeI T e = none) ∧ ∀ x, wholeI S e = some x → Full T x.2 ∨
        ∃ y, wholeI T e = some y ∧ Like x.1 y.1 ∧ Grown T x.2 y.2 := by
  -- Strategy: two choices, one tried after the other.
  have h1 : ∀ (S : List U256) x, (fuse e).bind (fusedI S) = some x →
      ∃ m, fuse e = some m ∧ fusedI S m = some x := fun S x h => Option.bind_eq_some_iff.1 h
  have h2 : ∀ (S : List U256) x, (limbShape e).bind (blockI S) = some x →
      ∃ b, limbShape e = some b ∧ blockI S b = some x := fun S x h => Option.bind_eq_some_iff.1 h
  have g1 : ∀ S T, Below S T → Agree T ((fuse e).bind (fusedI S)) ((fuse e).bind (fusedI T)) := by
    intro S T h
    cases fuse e with
    | none => exact .none
    | some m => exact (fusedI_takes m).agree S T h
  have g2 : ∀ S T, Below S T →
      Agree T ((limbShape e).bind (blockI S)) ((limbShape e).bind (blockI T)) := by
    intro S T h
    cases limbShape e with
    | none => exact .none
    | some m => exact (blockI_takes m).agree S T h
  refine ⟨fun S x h => ?_, fun S T h => ?_⟩
  · simp only [wholeI, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · obtain ⟨m, -, h⟩ := h1 _ _ h; exact (fusedI_takes m).grow _ _ h
    · obtain ⟨b, -, h⟩ := h2 _ _ h; exact (blockI_takes b).grow _ _ h
  · unfold wholeI
    have g1 := g1 S T h
    have g2 := g2 S T h
    have l1 := h1 S
    have l1' := h1 T
    have l2 := h2 S
    have l2' := h2 T
    generalize (fuse e).bind (fusedI S) = r at *
    generalize (fuse e).bind (fusedI T) = r' at *
    generalize (limbShape e).bind (blockI S) = t at *
    generalize (limbShape e).bind (blockI T) = t' at *
    cases g1 with
    | none =>
      cases g2 with
      | none => exact ⟨fun _ => rfl, fun x h => by cases h⟩
      | full hf => exact ⟨fun h => (by cases h), fun x h => by cases h; exact .inl hf⟩
      | @some x y hG =>
        refine ⟨fun h => (by cases h), fun x h => ?_⟩
        cases h
        obtain ⟨b, e1, a1⟩ := l2 _ rfl
        obtain ⟨b', e2, a2⟩ := l2' _ rfl
        rw [e1] at e2; cases e2
        exact .inr ⟨y, rfl, blockI_like a1 a2, hG⟩
    | full hf => exact ⟨fun h => (by cases h), fun x h => by cases h; exact .inl hf⟩
    | @some x y hG =>
      refine ⟨fun h => (by cases h), fun x h => ?_⟩
      cases h
      obtain ⟨b, e1, a1⟩ := l1 _ rfl
      obtain ⟨b', e2, a2⟩ := l1' _ rfl
      rw [e1] at e2; cases e2
      exact .inr ⟨y, rfl, fusedI_like a1 a2, hG⟩

/-- When the second piece makes the larger table full, so does the whole. -/
theorem full_of_seq {E F : CEmitter} {S T S' : List U256} {c : List CInstr} (hE : Follows E)
    (h : seqC E F S = .ok (c, S'))
    (hF : ∀ S1 c S', S ⊆ S1 → F S1 = .ok (c, S') → Full T S') : Full T S' := by
  obtain ⟨⟨c1, S1⟩, h1, h⟩ := bind_ok h
  obtain ⟨⟨c2, S2⟩, h2, h⟩ := bind_ok h
  cases h
  exact hF _ _ _ (hE.grow h1) h2

/-- **The emission does the same from a larger table.**

    In words: when `emitC` succeeds for the expression `e` from the table `S`, it succeeds from
    every table `T` that contains `S`, with the same instructions up to the positions of constants,
    and it adds to `T` the constants of the first run that are not there yet. The exception: `T` and
    these constants are together more than 256.

    What it does not say: that `emitC` succeeds from `S`.

    Used by `gates_total` (`Total.lean`), with the empty table for `S`. -/
theorem emitC_follows : ∀ (n : Nat) (e : QExpr (Fr p)), Follows (emitC n e) := by
  -- Strategy: induction on the bound. First the growth, one case per branch of `emitC`; then the
  -- comparison, where each choice of the first run is that of the second, or `T` gets full.
  intro n
  induction n with
  | zero => exact fun e => .error _
  | succ n ih =>
    intro e
    have grow : ∀ ⦃S c S'⦄, emitC (n + 1) e S = .ok (c, S') → S ⊆ S' := by
      intro S c S' h
      unfold emitC at h
      split at h
      · exact ((ih _).seq (.one _)).grow h
      split at h
      · next hw => cases h; exact (wholeI_follows e).1 _ _ hw
      split at h
      · exact (((ih _).seq (blockC_follows _)).seq (.one _)).grow h
      split at h
      · obtain ⟨⟨k, S1⟩, h1, h⟩ := bind_ok h
        cases h
        unfold liftQ Except.mapError at h1
        split at h1 <;> cases h1
        next h1 => exact (slot_correct h1).2.subset
      · exact (pushMemC_follows _).grow h
      · split at h
        · exact ((ih _).seq (added_follows _)).grow h
        · exact ((ih _).seq (added_follows _)).grow h
        · exact (binC_follows _ _ _ (ih _) (ih _)).grow h
      · exact (binC_follows _ _ _ (ih _) (ih _)).grow h
      · exact ((ih _).seq (.one _)).grow h
    refine ⟨grow, fun S T hST c S' h hF => ?_⟩
    unfold emitC at h ⊢
    cases hp : pow5Base e with
    | some b =>
      simp only [hp] at h ⊢
      exact ((ih b).seq (.one _)).follow hST h hF
    | none =>
    simp only [hp] at h ⊢
    obtain ⟨w0, w1⟩ := (wholeI_follows e).2 S T hST
    cases hw : wholeI S e with
    | some x =>
      simp only [hw] at h
      cases h
      rcases w1 x hw with hf | ⟨y, hy, hl, hG⟩
      · exact absurd hf hF
      · simp only [hy]
        exact ⟨[y.1], y.2, rfl, .cons hl .nil, hG⟩
    | none =>
    simp only [hw, w0 hw] at h ⊢
    obtain ⟨s0, s1⟩ := splitC_follows e hST
    cases hs : splitC S e with
    | some x =>
      obtain ⟨b, r⟩ := x
      simp only [hs] at h
      rcases s1 b r hs with ht | hf
      · simp only [ht]
        exact (((ih r).seq (blockC_follows b)).seq (.one _)).follow hST h hF
      · refine absurd ?_ hF
        obtain ⟨⟨c1, S1⟩, h1, h⟩ := bind_ok h
        cases h
        exact full_of_seq (ih r) h1 hf
    | none =>
    simp only [hs, s0 hs] at h ⊢
    cases e with
    | const x =>
      refine (Follows.const (w := frWord x) (f := fun c => if c ≤ 255 then .base (.pushConstU8 c)
        else .pushConst c) fun c c' h h' => ?_).follow hST h hF
      simp only [h, h', ite_true]
      exact ⟨rfl, rfl, rfl⟩
    | mem m => exact (pushMemC_follows m).follow hST h hF
    | mul a b => exact (binC_follows .mul a b (ih a) (ih b)).follow hST h hF
    | neg a => exact ((ih a).seq (.one _)).follow hST h hF
    | add a b =>
      dsimp only at h ⊢
      obtain ⟨b0, b1⟩ := addedOf_follows b hST
      obtain ⟨a0, a1⟩ := addedOf_follows a hST
      cases hb : addedOf S b with
      | some x =>
        simp only [hb] at h
        rcases b1 x hb with ht | hf
        · simp only [ht]; exact ((ih a).seq (added_follows x)).follow hST h hF
        · exact absurd (full_of_seq (ih a) h hf) hF
      | none =>
      simp only [hb, b0 hb] at h ⊢
      cases ha : addedOf S a with
      | some x =>
        simp only [ha] at h
        rcases a1 x ha with ht | hf
        · simp only [ht]; exact ((ih b).seq (added_follows x)).follow hST h hF
        · exact absurd (full_of_seq (ih b) h hf) hF
      | none =>
        simp only [ha, a0 ha] at h ⊢
        exact (binC_follows .add a b (ih a) (ih b)).follow hST h hF

end

end Midfall.Proofs.Quotient
