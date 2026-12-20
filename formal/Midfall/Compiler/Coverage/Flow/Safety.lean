import Midfall.Compiler.Coverage.Flow.Path

/-! The full parser safety predicate follows from cursor bounds and persistent footprint separation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {a b d k v p n q m u w : Nat} {s : Slot} {ss ts : List Slot}
  {xs ys : List Effect} {x : Cell}

theorem spare_append (h : Spared a k xs) (g : Spared a k ys) : Spared a k (xs ++ ys) := by
  intro e he
  exact (List.mem_append.mp he).elim (h e) (g e)

theorem slot_spared (p : Nat) (hr : buf + s.nextSize n ≤ x.1)
    (hx : ∀ y ∈ owned s, disjoint x y) : Spared x.1 x.2 (s.effects buf p n) := by
  cases s <;> simp [Slot.effects,Slot.nextSize,Spared,Effect.spares,disjoint,owned,Away]
    at hr hx ⊢ <;> omega

theorem Path.spares (h : Path v p n q m ss) (hv : v ≤ x.1)
    (hx : ∀ y ∈ cells ss, disjoint x y) : Spared x.1 x.2 (script buf p n ss) := by
  induction h with
  | nil => simp [Spared,script]
  | cons hr _ _ ih =>
    rw [cells_cons] at hx
    rw [script]
    exact spare_append (slot_spared _ (hr.trans hv) fun y hy => hx y (List.mem_append_left _ hy))
      (ih fun y hy => hx y (List.mem_append_right _ hy))

theorem safe_head (hr : buf + s.nextSize n ≤ v) (ha : agrees p s)
    (hs : (owned s).Pairwise disjoint)
    (hx : ∀ y ∈ owned s, v ≤ y.1 ∧ Spared y.1 y.2 xs) :
    s.Safe buf p n xs := by
  cases s <;> simp [Slot.Safe,Slot.nextSize,agrees,owned,disjoint] at hr ha hs hx ⊢
  · exact ⟨hr.trans hx.1,hx.2⟩
  · exact ⟨hr.trans hx.1,hx.2⟩
  · exact ha
  · exact ⟨hr.trans hx.1,hx.2⟩
  · exact ⟨ha,hr.trans hx.1.1,hr.trans hx.2.1,hs,hx.1.2,hx.2.2⟩

theorem Path.safe (h : Path v p n q m ss) (hs : (cells ss).Pairwise disjoint)
    (hx : ∀ y ∈ cells ss, v ≤ y.1) : Parser.safe buf p n ss = true := by
  induction h with
  | nil => rfl
  | cons hr ha h ih =>
    rw [cells_cons,List.pairwise_append] at hs
    rw [cells_cons] at hx
    simp only [Parser.safe,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨safe_head hr ha hs.1 ?_,ih hs.2.1 fun y hy => hx y (List.mem_append_right _ hy)⟩
    intro y hy
    have hv := hx y (List.mem_append_left _ hy)
    exact ⟨hv,h.spares hv (hs.2.2 _ hy)⟩

theorem public_spared (k : Nat) (ps : List Nat) (ha : a+32*ps.length ≤ v) :
    Spared v k (publicWords a ps) := by
  induction ps generalizing a with
  | nil => simp [Spared,publicWords]
  | cons p ps ih =>
    rw [List.length_cons] at ha
    rw [publicWords]
    intro e he
    rcases List.mem_cons.mp he with h|h
    · subst e
      exact Or.inr (by omega)
    · exact ih (a := a+32) (by omega) _ h

theorem preamble_spared (k : Nat) (ps : List Nat) (ha : buf+192+32*ps.length ≤ v) :
    Spared v k (preamble buf v ps.length ps) := by
  rw [preamble]
  refine spare_append (spare_append ?_ (public_spared k ps ha)) ?_
  · simp [Spared,startWords,Effect.spares,Away]
    omega
  · simp [Spared,Effect.spares]

namespace Site
variable (z : Site)

theorem safe : Parser.safe buf z.pc z.beginN z.all = true :=
  z.path.safe z.reserve.separate (fun y hy => le_trans (Nat.le_add_right _ _) (z.reserve.bounds y hy).1)

theorem script_spared : Spared z.v z.bytes z.scriptAll :=
  z.path.spares (x := (z.v,z.bytes)) le_rfl (fun y hy => Or.inl (z.reserve.bounds y hy).1)

theorem spared : Spared z.v z.bytes z.events := by
  have hh : z.positions.length = z.n := by simp [positions,instanceOffsets]
  have hv := z.start_bound
  unfold beginN at hv
  rw [events]
  refine spare_append (spare_append ?_ z.script_spared) (by simp [Spared,Effect.spares])
  rw [← hh]
  exact preamble_spared _ _ (by omega)

end Site

#assert_axioms Site.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.spared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
