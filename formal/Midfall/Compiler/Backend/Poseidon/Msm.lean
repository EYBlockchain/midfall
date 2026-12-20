import Midfall.Compiler.Backend.Poseidon.Group

/-!
A checked MSM reduction. Rewriting to the effective coefficient/base
pairs uses the verifier's actual zero filtering and truncating zip. Each
candidate row and the ordered sum are checked independently.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1msmModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1msmModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

abbrev Row := Nat × Pair
abbrev Term := Fr r × G₁z
abbrev MSM := MSMKZG (Fr r) G₁z

def terms (m : MSM) : List Term :=
  (m.scalars.toList.zip m.bases.toList).filterMap fun (s,p) =>
    if s = 0 then none else some (s,p)

def view (x : Term) : Row := (x.1.val, g1zPair x.2)
def rows (m : MSM) : List Row := (terms m).map view

def scale (x : Row) : Pair := affineSmul fpOps x.1 x.2

private theorem expand (xs : List Term) (s : G₁z) :
    g1zPair (xs.foldl (fun acc x => acc * gsmul x.1 x.2) s) =
      ((xs.map view).map scale).foldl (affineAdd fpOps) (g1zPair s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    erw [ih, pair_add _ _ 0, ops_eq, pair_smul _ _ [], mul_eq]
    rfl

theorem eval_pair (m : MSM) : g1zPair m.eval =
    ((rows m).map scale).foldl (affineAdd fpOps) (0,0) := by
  erw [Lowering.MSMKZG.eval_eq_msmSpecific]
  exact expand (terms m) 1

structure Scaled where
  row : Row
  value : Pair
  law : scale row = value

abbrev Record := Row × Pair × Advice

def multiply (v : Record) (h : mul v.1.1 v.1.2 v.2.2 = v.2.1) : Scaled :=
  ⟨v.1, v.2.1,(mul_eq _ _ _).symm.trans h⟩

def stepAdd (s : Pair × List Nat) (p : Pair) : Pair × List Nat :=
  (affineAdd (ops (s.2.headD 0)) s.1 p, s.2.tail)

def sum (xs : List Pair) (a : List Nat) : Pair :=
  (xs.foldl stepAdd ((0,0),a)).1

theorem sum_eq (xs : List Pair) (a : List Nat) :
    sum xs a = xs.foldl (affineAdd fpOps) (0,0) :=
  (@List.foldl_hom (Pair × List Nat) Pair Pair Prod.fst stepAdd (affineAdd fpOps)
    xs ((0,0),a) (by intros; simp only [stepAdd,ops_eq])).symm

theorem eval_checked (m : MSM) (xs : List Scaled) (a : List Nat)
    (h : rows m = xs.map Scaled.row) : g1zPair m.eval = sum (xs.map Scaled.value) a := by
  rw [eval_pair,h,sum_eq,List.map_map]
  exact congrArg (fun l => l.foldl (affineAdd fpOps) (0,0))
    (List.map_congr_left (fun _ _ => Scaled.law _))

def record (row : Row) : Record :=
  let a := advice row.1 row.2
  (row,mul row.1 row.2 a,a)

def recordSum (xs : List Scaled) : List Nat := Id.run do
  let mut p := (0,0)
  let mut a := []
  for x in xs do
    let d := slopeAdvice p x.value
    p := affineAdd (ops d) p x.value
    a := d :: a
  return a.reverse

#assert_axioms eval_checked [propext, Classical.choice, Quot.sound] native []

end Fast

end F1
end Midfall.CheckedGenerator.Backend
