import Midfall.Compiler.Backend.Poseidon.Data

/-!
A checked trace of inverses accelerates kernel evaluation of BLS12-381 G1.
Any invalid advice falls back to the literal Fermat implementation.
Soundness holds with no assumptions on the trace.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1fastModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1fastModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

abbrev Pair := Nat × Nat
abbrev Advice := List Pair

def inverse (x d : Nat) : Option Nat :=
  if d == 0 then none
  else if d < blsP && x < blsP && (d*x) % blsP == 1 then some x
  else fpInv d

theorem inverse_eq (x : Nat) : inverse x = fpInv := by
  funext d
  unfold inverse
  split
  · rename_i h
    rw [beq_iff_eq] at h
    subst d
    simp [fpInv]
  · rename_i hn
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      have hdx : (d : ZMod blsP) * x = 1 := by
        apply ZMod.val_injective
        rw [← Nat.cast_mul,ZMod.val_natCast,ZMod.val_one,h.2]
      have hd : d ≠ 0 := fun he => hn (beq_iff_eq.mpr he)
      unfold fpInv
      rw [Nat.mod_eq_of_lt h.1.1,ite_eq_right hn,
        modPow_inv d (Nat.pos_of_ne_zero hd) h.1.1, inv_eq_of_mul_eq_one_right hdx,
        ZMod.val_natCast, Nat.mod_eq_of_lt h.1.2]
    · rfl

def ops (x : Nat) : FieldOps Nat := {fpOps with inv := inverse x}

theorem ops_eq (x : Nat) : ops x = fpOps := by rw [ops,inverse_eq]; rfl

abbrev PairState := Pair × Pair

def step (n : Nat) (st : PairState × Advice) (i : Nat) : PairState × Advice :=
  let a := st.2.headD (0,0)
  (((if n.testBit i then affineAdd (ops a.1) st.1.1 st.1.2 else st.1.1),
      affineDouble (ops a.2) st.1.2), st.2.tail)

def mul (n : Nat) (p : Pair) (advice : Advice) : Pair :=
  ((List.range (Nat.log2 n + 1)).foldl (step n) (((0,0),p), advice)).1.1

theorem mul_eq (n : Nat) (p : Pair) (a : Advice) :
    mul n p a = affineSmul fpOps n p := by
  let original (st : PairState) (i : Nat) :=
    (if n.testBit i then affineAdd fpOps st.1 st.2 else st.1, affineDouble fpOps st.2)
  have h := @List.foldl_hom (PairState × Advice) PairState Nat Prod.fst
    (step n) original (List.range (Nat.log2 n + 1)) (((0,0),p), a)
    (by intros; simp only [step, ops_eq, original])
  exact congrArg Prod.fst h.symm

/-- The actual torsion check is carried out on the affine coordinates. -/
def valid (p : Pair) (a : Advice) : Bool :=
  decide (p.1 < blsP ∧ p.2 < blsP) && affineOnCurve fpOps p && mul blsR p a == (0,0)

def point (p : Pair) (a : Advice) (h : valid p a = true) : G₁z :=
  let facts := Bool.and_eq_true_iff.mp h
  let coords := Bool.and_eq_true_iff.mp facts.1
  let f : FpFrame := ⟨p,coords.2⟩
  let hc : CanonicalFrame f := show p.1 < blsP ∧ p.2 < blsP from of_decide_eq_true coords.1
  let hzero : blsR • emb f = 0 :=
    (nsmul_emb_eq_zero_iff blsR f (smulFrame_canonic blsR f hc)).mpr
      ((mul_eq blsR p a).symm.trans (beq_iff_eq.mp facts.2))
  ⟨Multiplicative.ofAdd (emb f), mem_zpowers_of_torsion f hzero⟩

theorem point_eq (p : Pair) (a : Advice) (h : valid p a = true) :
    g1zPair (point p a h) = p := by
  let coords := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  exact ptPair_emb ⟨p,coords.2⟩ (show p.1 < blsP ∧ p.2 < blsP from of_decide_eq_true coords.1)

#assert_axioms mul_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms point [propext, Classical.choice, Quot.sound] native []




/-- Untrusted witness producer. Its only output is a list of natural
numbers. It can be replaced without changing either correctness proof. -/
def invert (d : Nat) := ((d : ZMod blsP)⁻¹).val

def slopeAdvice (p q : Pair) : Nat :=
  if fpOps.beq p.1 q.1 then invert (fpOps.mul 2 p.2) else invert (fpOps.sub q.1 p.1)

def advice (n : Nat) (p : Pair) : Advice := Id.run do
  let mut acc := (0,0)
  let mut pow := p
  let mut hints := []
  for i in List.range (Nat.log2 n + 1) do
    let v := if n.testBit i then slopeAdvice acc pow else 0
    let w := invert (fpOps.mul 2 pow.2)
    if n.testBit i then acc := affineAdd (ops v) acc pow
    pow := affineDouble (ops w) pow
    hints := (v,w) :: hints
  return hints.reverse


def checked (q : Pair × Advice) (h : valid q.1 q.2 = true) : G₁z := point q.1 q.2 h

theorem checked_pair (q : Pair × Advice) (h : valid q.1 q.2 = true) :
    g1zPair (checked q h) = q.1 := point_eq _ _ _

end Fast
end F1
end Midfall.CheckedGenerator.Backend
