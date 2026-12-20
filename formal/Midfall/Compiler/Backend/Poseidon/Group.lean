import Midfall.Compiler.Backend.Poseidon.Field

/-!
Transport affine certificates to the public BLS subgroup. Each claimed
product carries the scalar and input point of the actual operation.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1actModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1actModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

theorem pair_injective : Function.Injective g1zPair := by
  intro x y e
  exact Option.some.inj ((g1zOfPair?_g1zPair x).symm.trans
    ((congrArg g1zOfPair? e).trans (g1zOfPair?_g1zPair y)))

theorem pair_add (P Q : G₁z) (a : Nat) :
    g1zPair (P * Q) = affineAdd (ops a) (g1zPair P) (g1zPair Q) := by
  let f := frameOf (g1zPoint P)
  let g := frameOf (g1zPoint Q)
  have h : g1zPoint (P * Q) = emb (addFrame f g) := by
    rw [g1zPoint_mul, ← emb_add]
    exact congrArg₂ (· + ·) (emb_frameOf _).symm (emb_frameOf _).symm
  rw [g1zPair, h, ptPair_emb _ (addFrame_canonic f g
    (canonical_frameOf _) (canonical_frameOf _)),ops_eq]
  rfl

theorem pair_smul (s : Fr r) (Q : G₁z) (a : Advice) :
    g1zPair (gsmul s Q) = mul s.val (g1zPair Q) a := by
  let f := frameOf (g1zPoint Q)
  have h : g1zPoint (gsmul s Q) = emb (smulFrame s.val f) :=
    (g1zPoint_gsmul Q s).trans ((congrArg (s.val • ·) (emb_frameOf _).symm).trans (emb_smul s.val f))
  rw [g1zPair, h, ptPair_emb _ (smulFrame_canonic _ f (canonical_frameOf _)),
    smulFrame_val, mul_eq]
  rfl

private theorem repr (Q : G₁z) (p : Pair) (h : g1zPair Q = p) :
    affineOnCurve fpOps p = true := h ▸ onCurve_ptPair (g1zPoint Q)

private theorem rep_eq (Q : G₁z) (p : Pair) (h : g1zPair Q = p) :
    Multiplicative.ofAdd (emb ⟨p,repr Q p h⟩) = Q.val := by
  subst p
  exact congrArg Multiplicative.ofAdd (emb_frameOf (g1zPoint Q))

/-- Use the result coordinates for subsequent execution. The embedded
point is provably equal to the original group expression. -/
def pack (Q : G₁z) (p : Pair) (h : g1zPair Q = p) : G₁z :=
  ⟨Multiplicative.ofAdd (emb ⟨p,repr Q p h⟩), (rep_eq Q p h).symm ▸ Q.property⟩

theorem pack_eq (Q : G₁z) (p : Pair) (h : g1zPair Q = p) : pack Q p h = Q :=
  Subtype.ext (rep_eq Q p h)

def action (Q : G₁z) (s : Fr r) (v : Pair × Advice)
    (h : mul s.val (g1zPair Q) v.2 = v.1) : G₁z :=
  pack (gsmul s Q) v.1 ((pair_smul s Q v.2).trans h)

theorem action_eq (Q : G₁z) (s : Fr r) (v : Pair × Advice)
    (h : mul s.val (g1zPair Q) v.2 = v.1) : action Q s v h = gsmul s Q :=
  pack_eq _ _ _

def recording (s : Fr r) (Q : G₁z) : Pair × Advice :=
  let p := g1zPair Q
  let a := advice s.val p
  (mul s.val p a, a)

#assert_axioms action_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_add [propext, Classical.choice, Quot.sound] native []

end Fast

end F1
end Midfall.CheckedGenerator.Backend
