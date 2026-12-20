import Midfall.Compiler.Backend.ExampleWire

/-!
A reduction rule for the public SRS in the example. Pairing with τ = 1
places the negative generator in the verifier key. The group order and
canonical coordinates identify its exact frame without running a second
large scalar multiplication inside each kernel check.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance keyModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance keyModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


private theorem canonical_pair {x y : Nat × Nat}
    (hx : x.1 < blsP) (hu : x.2 < blsP) (hy : y.1 < blsP) (hv : y.2 < blsP)
    (h : ofNatPair x = ofNatPair y) : x = y := by
  rw [ofNatPair_eq_iff, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hv] at h
  exact Prod.ext h.1 h.2

theorem canonical_frame {P Q : Fp2Frame} (hp : CanonicalFrame2 P)
    (hq : CanonicalFrame2 Q) (h : emb2 P = emb2 Q) : P = Q := by
  by_cases hz : emb2 P = 0
  · exact Subtype.ext <| ((emb2_eq_zero_iff_canonical P hp).mp hz).trans
      ((emb2_eq_zero_iff_canonical Q hq).mp (h.symm.trans hz)).symm
  have hp' := mt (emb2_eq_zero_iff P).mpr hz
  have hq' := mt (emb2_eq_zero_iff Q).mpr (fun e => hz (h.trans e))
  rw [emb2, emb2, dite_eq_right hp', dite_eq_right hq'] at h
  obtain ⟨hx,hy⟩ := WeierstrassCurve.Affine.Point.some.inj h
  exact Subtype.ext <| Prod.ext
    (canonical_pair hp.1 hp.2.1 hq.1 hq.2.1 hx)
    (canonical_pair hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2 hy)

theorem generator_frame : g2foldFrame (g2foldExp 1) = h2Frame := by
  apply canonical_frame (g2foldFrame_canonical _) h2Frame_canonical
  rw [g2foldFrame_emb, g2foldExp_val 1 (by decide +kernel), one_smul]

theorem inverse_frame : g2foldFrame (g2foldExp 1)⁻¹ = negH2Frame := by
  apply canonical_frame (g2foldFrame_canonical _) (by
    unfold CanonicalFrame2
    decide +kernel)
  apply add_left_cancel (a := emb2 h2Frame)
  rw [emb2_add_witness.1, g2foldFrame_emb, add_comm, ← succ_nsmul,
    show ((g2foldExp 1)⁻¹).toAdd.val + 1 = blsR by decide +kernel]
  exact r_nsmul_emb2_h2


def frame2 (Q : G2fold) : Fp2Frame :=
  if Q = g2foldExp 1 then h2Frame
  else if Q = (g2foldExp 1)⁻¹ then negH2Frame else g2foldFrame Q

theorem frame2_eq : frame2 = g2foldFrame := by
  funext Q
  unfold frame2
  split
  · rename_i he
    rw [he, generator_frame]
  split
  · rename_i he
    rw [he, inverse_frame]
  · rfl

def encode2 (Q : G2fold) : Bytes := g2PointBytes (frame2 Q).1

theorem encode2_eq : encode2 = g2foldToEip := by
  unfold encode2
  rw [frame2_eq]
  rfl

private theorem extract64 (P : Fp2Frame) (n : Nat) (h : n + 64 ≤ 256) :
    (g2PointBytes P.1).extract n (n+64) = bytesSlice (g2PointBytes P.1) n 64 := by
  have hs : (g2PointBytes P.1).size = 256 := g2PointBytes_size _
  rw [bytesSlice, hs, Nat.min_eq_left (show n ≤ 256 by omega), Nat.min_eq_left h]
  exact ByteArray.ext ByteArray.data_extract

private def coords (P : (Nat × Nat) × Nat × Nat) : G2AffineRepr :=
  let le (x : Nat) := bytesToNats (natToBytesLE x 48)
  ⟨some ((le P.1.1,le P.1.2),(le P.2.1,le P.2.2)),false⟩

private def coordsAt (bs : Bytes) : G2AffineRepr :=
  let get (i j : Nat) := bytesToNatBE (bs.extract i j)
  coords ((get 0 64,get 64 128),(get 128 192,get 192 256))

private theorem coords_eq (P : Fp2Frame) (h : CanonicalFrame2 P) :
    coordsAt (g2PointBytes P.1) = coords P.1 := by
  simp only [coordsAt]
  rw [extract64 P 0 (by decide), extract64 P 64 (by decide),
    extract64 P 128 (by decide), extract64 P 192 (by decide),
    bytesSlice_g2PointBytes_x0, bytesSlice_g2PointBytes_x1,
    bytesSlice_g2PointBytes_y0, bytesSlice_g2PointBytes_y1,
    bytesToNatBE_fpCoordBytes _ h.1, bytesToNatBE_fpCoordBytes _ h.2.1,
    bytesToNatBE_fpCoordBytes _ h.2.2.1, bytesToNatBE_fpCoordBytes _ h.2.2.2]

def repr2 (Q : G2fold) : G2AffineRepr :=
  if Q == 1 then ⟨none,true⟩ else coords (frame2 Q).1

-- Expose the four constant windows without unfolding ByteArray.extract.
open Lean Elab Tactic Meta in
private theorem repr_at (Q : G2fold) :
    codecs.g2Repr Q = if Q == 1 then ⟨none,true⟩ else coordsAt (g2foldToEip Q) := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

theorem repr2_eq : repr2 = codecs.g2Repr := by
  funext Q
  rw [repr_at, repr2, frame2_eq, g2foldToEip, coords_eq _ (g2foldFrame_canonical _)]

def fx : Input :=
  { input with encG2 := encode2, codecs := { codecs with g2Repr := repr2 } }

theorem input_eq : fx = input := by
  rw [fx, encode2_eq, repr2_eq]
  rfl

#assert_axioms inverse_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms input_eq [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
