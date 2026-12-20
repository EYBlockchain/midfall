import Midfall.Compiler.Public.Pinned

/-! Public G2 input. The executable code takes a 256-byte EIP point,
checks width, canonical coordinates, curve and subgroup, and computes
its inverse directly in the base-field extension. The exponent carrier
appears only in the proof connecting those bytes to the pinned model. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances
open WeierstrassCurve.Affine

/-- Parse and validate an EIP G2 point. Rechecking the entire frame
excludes any padding or surplus bytes ignored by a coordinate read. -/
def readG2 (bs : Bytes) : Option (AffinePt (Nat × Nat)) := do
  guard (bs.size = 256)
  let p ← g2Of? bs
  guard (g2PointBytes p = bs)
  guard (g2PointValid p)
  return p

def negative (bs : Bytes) : Option Bytes :=
  (readG2 bs).map fun p => g2PointBytes (affineNeg fp2Ops p)

theorem readG2_iff {bs : Bytes} {p : AffinePt (Nat × Nat)} :
    readG2 bs = some p ↔ bs.size = 256 ∧ g2Of? bs = some p ∧
      g2PointBytes p = bs ∧ g2PointValid p = true := by
  simp [readG2,guard,Option.bind_eq_some_iff]
  intro _
  constructor
  · rintro ⟨a,b,c,d,hp,hb,hv,rfl⟩
    exact ⟨hp,hb,hv⟩
  · rintro ⟨hp,hb,hv⟩
    exact ⟨_,_,_,_,hp,hb,hv,rfl⟩

theorem readG2_point (s : G2fold) : readG2 (g2foldToEip s) = some (g2foldFrame s).1 :=
  readG2_iff.mpr ⟨g2foldToEip_size s,g2Of?_g2foldToEip s,rfl,g2PointValid_g2fold s⟩

private theorem canonical_ext {a b : Nat × Nat}
    (a₀ : a.1 < blsP) (a₁ : a.2 < blsP) (b₀ : b.1 < blsP) (b₁ : b.2 < blsP)
    (h : ofNatPair a = ofNatPair b) : a = b := by
  have e := (ofNatPair_eq_iff a b).mp h
  rw [Nat.mod_eq_of_lt a₀,Nat.mod_eq_of_lt a₁,Nat.mod_eq_of_lt b₀,Nat.mod_eq_of_lt b₁] at e
  exact Prod.ext e.1 e.2

private theorem canonical_neg (a : Nat × Nat) :
    (fp2Ops.neg a).1 < blsP ∧ (fp2Ops.neg a).2 < blsP :=
  ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

private theorem negY_eq (x y : Fp2) : W2.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY,show W2.a₁ = 0 from rfl,show W2.a₃ = 0 from rfl]

private theorem neg_frame (P Q : Fp2Frame) (hp : CanonicalFrame2 P) (hq : CanonicalFrame2 Q)
    (he : -(emb2 P) = emb2 Q) : affineNeg fp2Ops P.1 = Q.1 := by
  by_cases h : affineIsInfinity fp2Ops P.1 = true
  · have zp := (emb2_eq_zero_iff P).mpr h
    have zq : emb2 Q = 0 := by rw [← he,zp,neg_zero]
    rw [affineNeg,ite_eq_left h,(emb2_eq_zero_iff_canonical P hp).mp zp,
      (emb2_eq_zero_iff_canonical Q hq).mp zq]
  · have k : ¬affineIsInfinity fp2Ops Q.1 = true := by
      rw [← emb2_eq_zero_iff,← he,neg_eq_zero,emb2_eq_zero_iff]
      exact h
    unfold emb2 at he
    rw [dite_eq_right h,dite_eq_right k,Point.neg_some] at he
    obtain ⟨hx,hy⟩ := Point.some.inj he
    rw [negY_eq,← ofNatPair_neg] at hy
    rw [affineNeg,ite_eq_right h]
    have hn := canonical_neg P.1.2
    exact Prod.ext (canonical_ext hp.1 hp.2.1 hq.1 hq.2.1 hx)
      (canonical_ext hn.1 hn.2 hq.2.2.1 hq.2.2.2 hy)

private theorem inverse_emb (s : G2fold) :
    -(emb2 (g2foldFrame s)) = emb2 (g2foldFrame s⁻¹) := by
  apply neg_eq_of_add_eq_zero_right
  rw [g2foldFrame_emb,g2foldFrame_emb,← add_smul,nsmul_emb2_h2_eq_zero_iff,
    ← ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact add_neg_cancel s.toAdd

theorem negative_point (s : G2fold) :
    negative (g2foldToEip s) = some (g2foldToEip s⁻¹) := by
  rw [negative,readG2_point,Option.map_some]
  exact congrArg (fun p => some (g2PointBytes p))
    (neg_frame _ _ (g2foldFrame_canonical s) (g2foldFrame_canonical s⁻¹) (inverse_emb s))

#assert_axioms readG2_iff [propext, Quot.sound] native []
#assert_axioms readG2_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms negative_point [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

