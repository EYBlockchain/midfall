import Midfall.Compiler.WidenedWitness.Wire

/-! A small computational representation for checking both encodings.
Coordinates are projected from actual subgroup elements. The sign is
obtained by comparing the two roots instead of recomputing a square
root in every kernel reduction. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.WidenedWitness

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance flatG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance flatG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.Lowering

private theorem sign_eq (x y : Fp) (hy : y * y = x * x * x + 4) :
    (y == rootFor x true) = decide ((-y).val ≤ y.val) := by
  let s := fpSqrt (x * x * x + 4)
  have h1 : (-rootFor x true).val ≤ (rootFor x true).val := by
    change (-(if decide (s.val > (-s).val) == true then s else -s)).val ≤
      (if decide (s.val > (-s).val) == true then s else -s).val
    simp only [beq_iff_eq,decide_eq_true_eq]
    split
    · omega
    · rw [neg_neg]
      omega
  have h0 : rootFor x false = -rootFor x true := by
    change (if decide (s.val > (-s).val) == false then s else -s) =
      -(if decide (s.val > (-s).val) == true then s else -s)
    cases decide (s.val > (-s).val) <;> simp
  have hr := rootFor_recover x y hy
  cases h : y == rootFor x true with
  | true => rw [beq_iff_eq.mp h, decide_eq_true h1]
  | false =>
    rw [h,h0] at hr
    rw [← hr,neg_neg,eq_comm,decide_eq_false_iff_not]
    intro e
    have eq := ZMod.val_injective _ (Nat.le_antisymm h1 e)
    exact (beq_eq_false_iff_ne.mp h) (hr.symm.trans eq)

inductive Flat where
  | fr (s : Fr r)
  | g1 (p : Nat × Nat)
  deriving DecidableEq

def flatten : Message → Flat
  | .fr s => .fr s
  | .g1 q => .g1 (g1zPair q)

def compress (p : Nat × Nat) : Bytes :=
  if p.1 == 0 && p.2 == 0 then
    ByteArray.mk (List.toArray (Nat.toUInt8 192 :: List.replicate 47 0))
  else
    let x := (p.1 : Fp)
    let y := (p.2 : Fp)
    let xb := natToBytesBE x.val 48
    let b0 := (xb.data[0]?.map UInt8.toNat).getD 0
    let sign : Nat := if (-y).val ≤ y.val then 1 else 0
    ⟨⟨Nat.toUInt8 ((b0 &&& 0x1f) ||| 0b1000_0000 ||| (sign <<< 5)) ::
        xb.data.toList.drop 1⟩⟩

theorem compressed_eq (q : G₁z) : g1CodecC.toCompressed q = compress (g1zPair q) := by
  change G1Affine.toCompressed (g1zAffine q) = _
  by_cases h : q = 1
  · subst q
    rw [show g1zAffine 1 = ⟨true, 0, 0⟩ by simp [g1zAffine, g1zPair_one], g1zPair_one]
    simp [G1Affine.toCompressed,compress]
  have hinf : (g1zAffine q).isInfinity = false := by rw [g1zAffine_eq_of_ne_one q h]
  have hon := g1zAffine_onCurve_of_ne_one q h
  rw [G1Affine.onCurve,hinf,Bool.false_or,beq_iff_eq] at hon
  have hcond : ¬ ((g1zPair q).1 == 0 && (g1zPair q).2 == 0) = true := by
    simp only [Bool.and_eq_true,beq_iff_eq]
    exact fun ⟨hx,hy⟩ => g1zPair_ne_zero_of_ne_one q h (Prod.ext hx hy)
  unfold G1Affine.toCompressed compress
  rw [ite_eq_right (by rw [hinf]; decide),ite_eq_right hcond]
  simp only [sign_eq _ _ hon,decide_eq_true_eq]
  rw [g1zAffine_eq_of_ne_one q h]

def Flat.wire : Flat → Bytes
  | .fr s => frToRepr s
  | .g1 p => compress p

def Flat.expanded : Flat → Bytes
  | .fr s => Midfall.frToInputBE s
  | .g1 p => g1PointBytes p

def flatWire (ms : List Flat) : List UInt8 :=
  ms.flatMap fun m => m.wire.data.toList

def flatCall (ms : List Flat) (u : Array (Fr r)) : List UInt8 :=
  let b := ms.flatMap fun m => m.expanded.data.toList
  header b.length ++ b ++ instances u

theorem wire_flat (ms : List Message) : wire ms = flatWire (ms.map flatten) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold wire flatWire at *
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
    cases m with
    | fr _ => rfl
    | g1 q => simp only [compressed,flatten,Flat.wire,compressed_eq]

theorem call_flat (ms : List Message) (u : Array (Fr r)) :
    call ms u = flatCall (ms.map flatten) u := by
  have h : payload ms =
      (ms.map flatten).flatMap fun m => m.expanded.data.toList := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      unfold payload at *
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
      cases m <;> rfl
  unfold call flatCall
  rw [h]

#assert_axioms compressed_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms wire_flat [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_flat [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.WidenedWitness
