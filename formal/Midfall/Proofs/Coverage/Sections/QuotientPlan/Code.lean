import Midfall.Proofs.Coverage.Sections.QuotientPlan.Emit

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Code: the code of an expression at moved addresses

## Purpose
The emitter gives, for a moved expression, the moved code with the same constants. Layer: coverage
(SPEC §3, §11).

## Main definitions
* `upI`: an instruction and a table, moved. `Added.up`: an added product, moved.

## Main statements
* `emitC_up`: **the code of a moved expression is the moved code.**
* `splitBlock_fit`, `pow5Base_fit`: what a recogniser leaves still fits.

## Proof strategy
Induction on the emitter's fuel, one branch after the other: the recognisers of the files before
find the moved form in the moved expression, and both runs take the same branch.

## Assumptions
`Fits d` for the words of the expression.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Quotient/Fuse.lean` (`emitC`; the Rust lines are in its docstrings).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Quotient
open Midfall.Halo2 (frWord)

section
variable {p : ℕ} {d : Nat}

/-! ### Operands with positions of constants -/

/-- Taking constants for a list of operands gives the same positions and the same table, whatever
    the operands' addresses are. -/
theorem slotsAll_up {α α' β β' : Type} {f : α → List U256 → Option (β × List U256)}
    {f' : α' → List U256 → Option (β' × List U256)} {u : α → α'} {w : β → β'}
    (hf : ∀ a T, f' (u a) T = (f a T).map fun r => (w r.1, r.2)) :
    ∀ (as : List α) (T : List U256),
      slotsAll f' (as.map u) T = (slotsAll f as T).map fun r => (r.1.map w, r.2) := by
  intro as
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro T
    rw [List.map_cons, slotsAll, slotsAll, hf]
    cases f a T with
    | none => rfl
    | some r =>
      simp only [Option.map_some, bind, Option.bind, ih]
      cases slotsAll f as r.2 <;> rfl

/-- The positions of a list's coefficients do not depend on the keys. -/
theorem slotLin_up {κ κ' : Type} (g : κ → κ') (ts : Lin p κ) (T : List U256) :
    slotLin (reKey g ts) T = (slotLin ts T).map fun r => (r.1.map fun t => (t.1, g t.2), r.2) :=
  slotsAll_up (fun a T => by dsimp only; cases slot8 T (frWord a.1) <;> rfl) ts T

/-- An instruction and a table, moved. -/
def upI (d : Nat) (r : CInstr × List U256) : CInstr × List U256 := (r.1.up d, r.2)

/-- The instruction of a limb block, moved, with the same table of constants. -/
theorem blockI_up (T : List U256) (b : Block p) :
    blockI T (b.up d) = (blockI T b).map (upI d) := by
  cases b with
  | lin ts =>
    simp only [Block.up, blockI, slotLin_up]
    cases slotLin ts T <;> rfl
  | row l ts =>
    simp only [Block.up, blockI, slotLin_up]
    cases slotLin ts T <;> rfl
  | pair l r cs =>
    simp only [Block.up, blockI]
    cases slotsAll _ cs T <;> rfl

/-- **The `modarith7` instruction**, moved, with the same table of constants. -/
theorem fusedI_up (T : List U256) (m : Fused p) :
    fusedI T (m.up d) = (fusedI T m).map (upI d) := by
  have hr := slotsAll_up (u := fun r : Nat × Lin p Nat => (r.1 + d, reKey (· + d) r.2))
    (w := fun r : Nat × List (Nat × Nat) => (r.1 + d, r.2.map fun t => (t.1, t.2 + d)))
    (f := fun r T => (slotLin r.2 T).map fun x => ((r.1, x.1), x.2))
    (f' := fun r T => (slotLin r.2 T).map fun x => ((r.1, x.1), x.2))
    fun r T => by dsimp only; rw [slotLin_up]; cases slotLin r.2 T <;> rfl
  have hq := slotsAll_up (u := fun r : Nat × Nat × List (Fr p) => (r.1 + d, r.2.1 + d, r.2.2))
    (w := fun r : Nat × Nat × List Nat => (r.1 + d, r.2.1 + d, r.2.2))
    (f := fun q T => (slotsAll (fun c T => slot8 T (frWord c)) q.2.2 T).map
      fun x => ((q.1, q.2.1, x.1), x.2))
    (f' := fun q T => (slotsAll (fun c T => slot8 T (frWord c)) q.2.2 T).map
      fun x => ((q.1, q.2.1, x.1), x.2))
    fun r T => by dsimp only; cases slotsAll _ r.2.2 T <;> rfl
  rw [fusedI, fusedI, lin_up, rows_up, pairs_up]
  simp only [Fused.up, bind, Option.bind]
  cases seedI T m.seed with
  | none => rfl
  | some r1 =>
  dsimp only
  rw [slotsAll_up (w := List.map fun t : Nat × Nat => (t.1, t.2 + d)) (slotLin_up _)]
  cases slotsAll slotLin m.lin r1.2 with
  | none => rfl
  | some r2 =>
  simp only [Option.map_some, hr]
  cases slotsAll _ m.rows r2.2 with
  | none => rfl
  | some r3 =>
  simp only [Option.map_some, hq]
  cases slotsAll _ m.pairs r3.2 with
  | none => rfl
  | some r4 =>
  simp only [Option.map_some, slotLin_up]
  cases slotLin m.mems r4.2 with
  | none => rfl
  | some r5 =>
  simp only [Option.map_some]
  cases slotLin m.prods r5.2 <;> rfl

/-! ### The emission -/

/-- Two emitters one after the other that give moved code each give moved code together. -/
theorem Up.seq {E E' F F' : CEmitter} (h : Up d E E') (h' : Up d F F') :
    Up d (seqC E F) (seqC E' F') := fun T => by
  rw [seqC, seqC, h T]
  cases E T with
  | error e => rfl
  | ok r =>
    simp only [Except.map, bind, Except.bind, upC, h' r.2]
    cases F r.2 with
    | error e => rfl
    | ok s => simp only [List.map_append]

/-- One instruction, moved. -/
theorem Up.one (i : CInstr) : Up d (oneC i) (oneC (i.up d)) := fun _ => rfl

/-- The code of a limb block, moved. -/
theorem blockC_up (b : Block p) : Up d (blockC b) (blockC (b.up d)) := fun T => by
  rw [blockC, blockC, blockI_up]; cases blockI T b <;> rfl

/-- The push of a word, moved: both addresses have two bytes, so the instruction is the same. -/
theorem pushMemC_up {m : QMem} (h : Fits d m) : Up d (pushMemC m) (pushMemC (m.up d)) := by
  cases m with
  | token t => exact Up.one _
  | lit q =>
    have h : q + d ≤ 65535 := h
    simp only [QMem.up, pushMemC, h, show q ≤ 65535 by omega, ite_true]
    exact Up.one _

/-- The added product, moved. -/
def _root_.Midfall.Gen.Quotient.Added.up (d : Nat) : Added p → Added p
  | .prodConst l r c => .prodConst (l + d) (r + d) c
  | .constMem q c => .constMem (q + d) c
  | .prod l r => .prod (l + d) (r + d)

/-- The product that one instruction can add to the stack is recognised after moving. -/
theorem addedOf_up (T : List U256) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    addedOf T (e.up d) = (addedOf T e).map (Added.up d) := by
  simp only [addedOf, factors_up h]
  cases factors e with
  | none => rfl
  | some x =>
    obtain ⟨cs, ms, ss⟩ := x
    rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩ <;> rcases ms with _ | ⟨q, _ | ⟨r, _ | ⟨s, ms⟩⟩⟩ <;>
      cases ss <;> simp only [Factors.up, Option.map_some, List.map_cons, List.map_nil] <;>
      first | rfl | (split <;> rfl)

/-- The code that adds a product, moved. -/
theorem added_up (x : Added p) : Up d x.code (x.up d).code := by
  cases x with
  | prodConst l r c => intro T; simp only [Added.up, Added.code]; cases slot8 T (frWord c) <;> rfl
  | constMem q c => intro T; simp only [Added.up, Added.code]; cases slot8 T (frWord c) <;> rfl
  | prod l r => exact Up.one _

/-- The code for an operand that needs no push is there before and after moving, or neither. -/
theorem leafC_up (o : QOp) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    (leafC o e = none ∧ leafC o (e.up d) = none) ∨
      ∃ E E', leafC o e = some E ∧ leafC o (e.up d) = some E' ∧ Up d E E' := by
  cases e with
  | const x =>
    refine .inr ⟨_, _, rfl, rfl, fun T => ?_⟩
    dsimp only
    cases slot T (frWord x) with
    | error e => rfl
    | ok r => cases o <;> simp only [QOp.constI] <;>
        (simp only [liftQ, Except.mapError, bind, Except.bind, Except.map, upC]; split <;> rfl)
  | mem m =>
    cases m with
    | token t =>
      exact .inr ⟨_, _, rfl, rfl, (Up.one _).seq (by cases o <;> exact Up.one _)⟩
    | lit q =>
      have h : q + d ≤ 65535 := h
      refine .inr ⟨_, _, rfl, rfl, ?_⟩
      simp only [h, show q ≤ 65535 by omega, ite_true]
      cases o <;> exact Up.one _
  | add | mul | neg => exact .inl ⟨rfl, rfl⟩

/-- **The code of a sum or a product**, moved: an operand needs no push before moving exactly when
    it needs none after. -/
theorem binC_up (o : QOp) {ea ea' eb eb' : CEmitter} {a b : QExpr (Fr p)}
    (ha : a.AllMem (Fits d)) (hb : b.AllMem (Fits d)) (h : Up d ea ea') (h' : Up d eb eb') :
    Up d (binC o ea eb a b) (binC o ea' eb' (a.up d) (b.up d)) := by
  unfold binC
  have hi : Up d (oneC o.instr) (oneC o.instr) := by cases o <;> exact Up.one _
  rcases leafC_up o hb with ⟨h1, h2⟩ | ⟨E, E', h1, h2, h3⟩ <;> rw [h1, h2]
  · rcases leafC_up o ha with ⟨h4, h5⟩ | ⟨E, E', h4, h5, h6⟩ <;> rw [h4, h5]
    · exact (h.seq h').seq hi
    · exact h'.seq h6
  · exact h.seq h3

/-- One instruction for the whole expression, moved. -/
theorem wholeI_up (T : List U256) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    wholeI T (e.up d) = (wholeI T e).map (upI d) := by
  refine or_up ?_ ?_
  · rw [fuse_up h]; cases fuse e with
    | none => rfl
    | some m => exact fusedI_up T m
  · rw [limbShape_up h]; cases limbShape e with
    | none => rfl
    | some b => exact blockI_up T b

/-- The block that is taken out of an expression, and the rest, moved. -/
theorem splitC_up (T : List U256) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    splitC T (e.up d) = (splitC T e).map fun s => (s.1.up d, s.2.up d) := by
  rw [splitC, splitC, splitBlock_up h]
  cases splitBlock e with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.filter_some, blockI_up, Option.isSome_map]
    split <;> rfl

/-- What is left after a block reads what the expression read. -/
theorem splitBlock_fit {e x : QExpr (Fr p)} {b : Block p} (h : splitBlock e = some (b, x))
    (he : e.AllMem (Fits d)) : x.AllMem (Fits d) := by
  have H := nonzero_keys (walk_mem 1 he)
  simp only [splitBlock] at h
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  next hf =>
  split at h <;> cases h
  refine (rebuild_den (fun _ => 0) _ _).2 (findBlock_rest H hf)

/-- The factors of a product read what the product reads. -/
theorem flatFactors_fit {F : Type} {P : QMem → Prop} {e : QExpr F} (h : e.AllMem P) :
    ∀ x ∈ flatFactors e, x.AllMem P := by
  induction e with
  | mul a b iha ihb =>
    intro x hx
    exact (List.mem_append.1 hx).elim (iha h.1 x) (ihb h.2 x)
  | _ => intro x hx; rw [List.mem_singleton.1 hx]; exact h

/-- The base of a fifth power reads what the power reads. -/
theorem pow5Base_fit {F : Type} [DecidableEq F] {P : QMem → Prop} {e b : QExpr F}
    (h : pow5Base e = some b) (he : e.AllMem P) : b.AllMem P := by
  have H := flatFactors_fit he
  unfold pow5Base at h
  split at h
  · next hf =>
    split at h <;> cases h
    exact H _ (by rw [hf]; exact List.mem_cons_self ..)
  · cases h

/-- **The code of a moved expression is the moved code**: the same instructions with the same
    constants, each address `d` bytes higher. -/
theorem emitC_up : ∀ (n : Nat) {e : QExpr (Fr p)}, e.AllMem (Fits d) →
    Up d (emitC n e) (emitC n (e.up d)) := by
  -- Strategy: induction on the fuel, one branch of the emitter after the other; the recognisers
  -- find the moved form, and what they leave is an expression that fits.
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro e h T
    have hneg : Up d (oneC (.base .neg)) (oneC (.base .neg)) := Up.one _
    have hadd : Up d (oneC (.base .add)) (oneC (.base .add)) := Up.one _
    rw [emitC, emitC, pow5Base_up]
    cases hb : pow5Base e with
    | some b => exact (ih (pow5Base_fit hb h)).seq (Up.one .pow5) T
    | none =>
    simp only [Option.map_none, wholeI_up T h]
    cases wholeI T e with
    | some r => rfl
    | none =>
    simp only [Option.map_none, splitC_up T h]
    cases hs : splitC T e with
    | some s =>
      have hx := splitBlock_fit (Option.eq_some_of_filter_eq_some hs) h
      exact (((ih hx).seq (blockC_up s.1)).seq hadd) T
    | none =>
    simp only [Option.map_none]
    cases e with
    | const x =>
      simp only [QExpr.up]
      cases slot T (frWord x) with
      | error e => rfl
      | ok r =>
        simp only [liftQ, Except.mapError, bind, Except.bind, Except.map, upC]; split <;> rfl
    | mem m => exact pushMemC_up h T
    | neg a => exact (ih (e := a) h).seq hneg T
    | mul a b => exact binC_up .mul h.1 h.2 (ih h.1) (ih h.2) T
    | add a b =>
      simp only [QExpr.up, addedOf_up T h.1, addedOf_up T h.2]
      cases addedOf T b with
      | some x => exact (ih h.1).seq (added_up x) T
      | none =>
      cases addedOf T a with
      | some x => exact (ih h.2).seq (added_up x) T
      | none => exact binC_up .add h.1 h.2 (ih h.1) (ih h.2) T

end

end Midfall.Proofs.Coverage.QuotientPlan
