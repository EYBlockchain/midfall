import Midfall.Compiler.Backend.Poseidon.Field

/-! Kernel evaluation of the EIP-2537 G2 frame. A table supplies the
inverse of each Fp² denominator norm. The optimized operation agrees
with the ordinary curve law for every table, even if incomplete. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.WidenedWitness.G2

open Midfall Midfall.Yul Midfall.Assumptions Midfall.Instances
open Backend.F1.Fast (Advice)

abbrev Coord := Nat × Nat
abbrev Point := AffinePt Coord
abbrev State := Point × Point

def norm (x : Coord) := (x.1 * x.1 + x.2 * x.2) % blsP

def ops (v : Nat) : FieldOps Coord :=
  { fp2Ops with inv := fun x =>
      if x.1 % blsP == 0 && x.2 % blsP == 0 then none
      else
        match Backend.F1.Fast.inverse v (norm x) with
        | none => none
        | some u => some ((x.1 * u) % blsP, (blsP - x.2 * u % blsP) % blsP) }

theorem ops_eq (v : Nat) : ops v = fp2Ops := by
  rw [ops,Backend.F1.Fast.inverse_eq]
  rfl

def step (n : Nat) (st : State × Advice) (i : Nat) : State × Advice :=
  let a := st.2.headD (0,0)
  (((if n.testBit i then affineAdd (ops a.1) st.1.1 st.1.2 else st.1.1),
      affineDouble (ops a.2) st.1.2), st.2.tail)

def mul (n : Nat) (p : Point) (hints : Advice) : Point :=
  ((List.range (Nat.log2 n + 1)).foldl (step n) ((((0,0),(0,0)),p),hints)).1.1

theorem mul_eq (n : Nat) (p : Point) (a : Advice) :
    mul n p a = affineSmul fp2Ops n p := by
  let run (st : State) (i : Nat) :=
    (if n.testBit i then affineAdd fp2Ops st.1 st.2 else st.1, affineDouble fp2Ops st.2)
  have h := @List.foldl_hom (State × Advice) State Nat Prod.fst
    (step n) run (List.range (Nat.log2 n + 1)) ((((0,0),(0,0)),p),a)
    (by intros; simp only [step,ops_eq,run])
  exact congrArg Prod.fst h.symm

theorem frame (s : G2fold) (hints : Advice) :
    (g2foldFrame s).1 = mul s.toAdd.val h2Pair hints :=
  (g2foldFrame_val s).trans (mul_eq ..).symm

private def slope (p q : Point) : Nat :=
  let d := if fp2Ops.beq p.1 q.1 then fp2Ops.mul (2,0) p.2 else fp2Ops.sub q.1 p.1
  Backend.F1.Fast.invert (norm d)

/-- Untrusted suggestion for the inverse table. -/
def advice (s : G2fold) : Advice := Id.run do
  let n := s.toAdd.val
  let mut acc : Point := ((0,0),(0,0))
  let mut pow := h2Pair
  let mut hints := []
  for i in List.range (Nat.log2 n + 1) do
    let v := if n.testBit i then slope acc pow else 0
    let w := slope pow pow
    if n.testBit i then acc := affineAdd (ops v) acc pow
    pow := affineDouble (ops w) pow
    hints := (v,w) :: hints
  return hints.reverse

#assert_axioms ops_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms mul_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms frame [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.WidenedWitness.G2
