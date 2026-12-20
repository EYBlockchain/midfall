import Midfall.Compiler.DirectLayout
import Midfall.LoweringV3.LagrangeRows

/-!
Straight-line Direct arithmetic at EVM word width. ADDMOD and MULMOD take
the full sum and product before reduction. Negation uses SUB on a reduced
field element, then ADDMOD to also handle zero.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV3.LagrangeRows Midfall.LoweringV3.QuotientRows

abbrev Heap := Nat → Word256

def word (n : Nat) : Word256 := BitVec.ofNat 256 n

inductive Tree where
  | lit (w : Word256)
  | load (p : Nat)
  | plus (a b : Tree)
  | times (a b : Tree)
  | neg (a : Tree)
  deriving Repr, DecidableEq

def Tree.eval (m : Heap) : Tree → Word256
  | .lit w => w
  | .load p => m (word p).toNat
  | .plus a b => wAddmodAt (a.eval m) (b.eval m) (word r)
  | .times a b => wMulmodAt (a.eval m) (b.eval m) (word r)
  | .neg a => wAddmodAt 0 (word r - a.eval m) (word r)

def tree (l : Layout) (gs : Gates) : Expr FrR → Tree
  | .constant x =>
      if pooled x then .load (l.constPtr ((pool gs).idxOf x)) else .lit (frWord x)
  | .simpleSelector _ => .lit 1
  | .slot s => .load (l.ptr s)
  | .sum a b => .plus (tree l gs a) (tree l gs b)
  | .product a b => .times (tree l gs a) (tree l gs b)
  | .negated a => .neg (tree l gs a)

structure Ready (l : Layout) (gs : Gates) (m : Heap) (read : Slot → FrR) : Prop where
  slots : ∀ g ∈ gs, ∀ s ∈ Vm.slots g.2, m (l.ptr s) = frWord (read s)
  constants : ∀ i w, (table gs)[i]? = some w → m (l.constPtr i) = w.value

theorem word_free {l : Layout} {p : Nat} (h : l.free p) : (word p).toNat = p := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := h.2.1
  omega

theorem neg_word (x : FrR) : wAddmodAt 0 (word r - frWord x) (word r) = frWord (-x) := by
  have h := frWord_sub (p := r) (by decide) 0 x
  rw [zero_sub] at h
  exact h.symm

theorem tree_eval {l : Layout} {gs : Gates} {m : Heap} {read : Slot → FrR}
    (ok : l.check gs = true) (mem : Ready l gs m read)
    (e : Expr FrR)
    (hs : ∀ s ∈ Vm.slots e, (l.resolve s = some (l.ptr s) ∧ l.free (l.ptr s)) ∧
      m (l.ptr s) = frWord (read s))
    (hc : ∀ x ∈ coefficients e, x ∈ pool gs) :
    (tree l gs e).eval m = frWord (e.eval read) := by
  induction e with
  | constant x =>
    rw [tree, Expr.eval]
    split
    · rename_i hx
      have used := hc x (by simp [coefficients, hx])
      rw [Tree.eval, word_free (pool_bound ok used)]
      exact mem.constants _ _ (table_at (List.getElem?_idxOf used))
    · rfl
  | simpleSelector i => rfl
  | slot s =>
    have h := hs s (by simp [Vm.slots])
    rw [tree, Expr.eval, Tree.eval, word_free h.1.2, h.2]
  | sum a b ha hb =>
    simp only [Vm.slots, coefficients, List.forall_mem_append] at hs hc
    rw [tree, Expr.eval, Tree.eval, ha hs.1 hc.1, hb hs.2 hc.2]
    exact (frWord_add (p := r) (by decide) _ _).symm
  | product a b ha hb =>
    simp only [Vm.slots, coefficients, List.forall_mem_append] at hs hc
    rw [tree, Expr.eval, Tree.eval, ha hs.1 hc.1, hb hs.2 hc.2]
    exact (frWord_mul (p := r) (by decide) _ _).symm
  | negated a ha =>
    rw [tree, Expr.eval, Tree.eval, ha hs hc, neg_word]

theorem gate_eval {l : Layout} {gs : Gates} {m : Heap} {read : Slot → FrR}
    (ok : l.check gs = true) (mem : Ready l gs m read) {g : Identity FrR} (hg : g ∈ gs) :
    (tree l gs g.2).eval m = frWord (g.2.eval read) :=
  tree_eval ok mem g.2
    (fun s hs => ⟨slot_bound ok hg hs, mem.slots g hg s hs⟩)
    (fun _ hx => mem_pool.mpr ⟨g, hg, hx⟩)

#assert_axioms neg_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_eval [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
