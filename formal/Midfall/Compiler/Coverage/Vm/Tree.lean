import Midfall.Compiler.Callback

/-! Structural field-expression depth counts emitted Yul operators, including both operators of canonical field negation. Each load and store has a whole 32-byte word above the Solidity scratch space. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)


def Word (p : Nat) : Prop := 128 ≤ p ∧ p+32 ≤ 2^256

def depth : Tree → Nat
  | .lit _ => 1
  | .load _ => 2
  | .plus x y | .times x y => max (depth x) (depth y) + 1
  | .neg x => depth x + 2

def Reads : Tree → Prop
  | .lit _ => True
  | .load p => Word p
  | .plus x y | .times x y => Reads x ∧ Reads y
  | .neg x => Reads x

def Shape (d : Nat) (t : Tree) : Prop := Reads t ∧ depth t ≤ d

def Fits (d : Nat) (w : Write) : Prop := Word w.dst ∧ Shape d w.rhs

def Valid (d : Nat) (ws : List Write) : Prop := ∀ w ∈ ws, Fits d w

theorem positive (t : Tree) : 1 ≤ depth t := by
  cases t <;> simp only [depth] <;> omega

theorem Reads.of_covered {B : Bindings} {t : Term}
    (h : ∀ p ∈ B.addresses, Word p) (ht : covered B t = true) : Reads (asTree t) := by
  induction t with
  | lit _ => trivial
  | load u =>
    obtain ⟨d,p⟩ := u
    exact h p (of_decide_eq_true
      (show decide (d = 0 ∧ p < 2^256 ∧ p ∈ B.addresses) = true from ht)).2.2
  | add x y ih jh | mul x y ih jh =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ht
    exact ⟨ih hx,jh hy⟩
  | neg x ih => exact ih ht

theorem Shape.mono {t : Tree} {d e : Nat} (h : Shape d t) (he : d ≤ e) :
    Shape e t := ⟨h.1,h.2.trans he⟩

theorem Fits.mono {w : Write} {d e : Nat} (h : Fits d w) (he : d ≤ e) : Fits e w :=
  ⟨h.1,h.2.mono he⟩

theorem Valid.mono {ws : List Write} {d e : Nat} (h : Valid d ws) (he : d ≤ e) : Valid e ws :=
  fun _ hw => (h _ hw).mono he

theorem horner {dst y d : Nat} {t : Term} (hx : Word dst) (hy : Word y)
    (ht : Shape d (asTree t)) (hd : 3 ≤ d) : Fits (d+1) (Callback.horner dst y t) := by
  refine ⟨hx,⟨⟨hx,hy⟩,ht.1⟩,?_⟩
  rw [Callback.horner]
  simp only [depth]
  have := ht.2
  omega

theorem lines {dst y d : Nat} {ts : List Term} (hx : Word dst) (hy : Word y)
    (ht : ∀ t ∈ ts, Shape d (asTree t)) (hd : 3 ≤ d) :
    Valid (d+1) (ts.map (Callback.horner dst y)) := by
  intro w hw
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hw
  exact horner hx hy (ht t hm) hd

#assert_axioms positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reads.of_covered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shape.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fits.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms horner [propext, Classical.choice, Quot.sound] native []
#assert_axioms lines [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

