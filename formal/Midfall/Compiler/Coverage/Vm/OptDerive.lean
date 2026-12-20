import Midfall.Compiler.Coverage.Vm.OptAtoms

/-! Derivations for the optimizer and the contiguous memory views they may read. Matrix products include every coefficient in the ordered grid. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

variable {as bs ds : List Coeff}

def View (b : Build) (p : Nat) (as : List Coeff) : Prop :=
  ∀ i a, as[i]? = some a → InputCell b (p+32*i) a

theorem View.word (h : View b p as) (hp : Writes.Printed b.layout b.gs) (hi : i < as.length) :
    Writes.Word (p+32*i) := (h i _ (List.getElem?_eq_getElem hi)).word hp

theorem View.base (h : View b p as) (hp : Writes.Printed b.layout b.gs) (hi : 0 < as.length) :
    Writes.Word p := by simpa using h.word hp hi

theorem View.take (h : View b p as) (n : Nat) : View b p (as.take n) := by
  intro i a ha
  rw [List.getElem?_take] at ha
  split at ha
  · exact h i a ha
  · contradiction

theorem contiguous (hz : ∀ z ∈ xs, genuine b z)
    (h : Emit.contiguous b xs = some p) : View b p (xs.map (value b)) := by
  unfold Emit.contiguous at h
  simp only [bind,Option.bind_eq_some_iff,guard,pure] at h
  obtain ⟨x,_,q,_,_,hg,he⟩ := h
  obtain rfl := Option.some.inj he
  split at hg
  · rename_i hq
    intro i a ha
    rw [List.getElem?_map] at ha
    obtain ⟨z,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact inputCell (hz z (List.mem_of_getElem? hx))
      (of_decide_eq_true (List.all_eq_true.mp hq (z,i) (List.mem_zipIdx_iff_getElem?.mpr hx)))
  · contradiction

noncomputable def inner (as bs : List Coeff) : Coeff := (as.zipWith (· * ·) bs).sum

noncomputable def product (cs xs ys : List Coeff) : Coeff :=
  (xs.zipIdx.map fun (x,i) =>
    x * (ys.zipIdx.map fun (y,j) => (cs[i+j]?).getD 0 * y).sum).sum

/-- Each constructor records the mathematical result and the exact code corresponding to it. -/
inductive Derives (b : Build) (k : Bool) (st : Stats) : Nat → Expr → Coeff → Prop where
  | lit (v : FrR) : Derives b k st 0 (num v.val) (scalar v)
  | read {p : Nat} {a : Coeff} : InputCell b p a → Derives b k st 0 (Emit.load (num p)) a
  | plus {d : Nat} {x y : Expr} {a a' : Coeff} :
      Derives b k st d x a → Derives b k st d y a' →
      Derives b k st (d+1) (Emit.plus x y) (a+a')
  | mul {d : Nat} {x y : Expr} {a a' : Coeff} :
      Derives b k st d x a → Derives b k st d y a' →
      Derives b k st (d+1) (Emit.mul x y) (a*a')
  | neg {d : Nat} {x : Expr} {a : Coeff} :
      Derives b k st d x a → Derives b k st (d+1) (Emit.neg x) (-a)
  | sub {d : Nat} {x : Expr} {a : Coeff} :
      Derives b k st d x a → Derives b k st (d+1) (.builtin .sub [.var "qo_r",x]) (-a)
  | power {d : Nat} {x : Expr} {a : Coeff} : 0 < st.powers →
      Derives b k st d x a → Derives b k st (d+1) (.call "qo_pow5" [x]) (a^5)
  | dot {p q n : Nat} {as bs : List Coeff} : 0 < st.dots → View b p as → View b q bs →
      as.length = n → bs.length = n → 0 < n → n ≤ 256 →
      Derives b k st 0 (sumCall b k p q n) (inner as bs)
  | conv {p q t n : Nat} {cs xs ys : List Coeff} : k = true → View b p cs → View b q xs →
      View b t ys → cs.length = 2*n-1 → xs.length = n → ys.length = n → 0 < n → n ≤ 32 →
      Derives b k st 0 (matrix b p q t n) (product cs xs ys)
  | mono {x : Expr} {d n : Nat} {a : Coeff} :
      Derives b k st d x a → d ≤ n → Derives b k st n x a

#assert_axioms View.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms View.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms View.take [propext, Classical.choice, Quot.sound] native []
#assert_axioms contiguous [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
