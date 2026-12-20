import Midfall.Compiler.Opening.Rows
import Midfall.Compiler.Opening.Powers

/-!
The last two MSM stages. Native `finalCom` may collapse the interiors
of all but the first bucket. The target interleaves their scalar terms
in a single multi-scalar multiplication. Both use the same x4 weights,
then add π at x3 and the base generator at −v.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def dot (xs ys : List Term) : Term :=
  (xs.zip ys).foldl (fun acc p => plus acc (times p.1 p.2)) (.lit 0)

def vTerm (n : Nat) (f : Term) : Term :=
  dot (qTerms n ++ [f]) (weights 3 (n+1))

def finalPoint (xs : Array Point) (f : Nat) : Point :=
  combinePoints (xs.toList ++ [unitPoint f]) (weights 3 (xs.size+1))

def rhsPoint (xs : Array Point) (f generator pi : Nat) (x3 v : Term) : Point :=
  scaled (.neg v) (unitPoint generator) ++ finalPoint xs f ++ scaled x3 (unitPoint pi)

theorem dot_fold (m : Memory) (ps : List (Term × Term)) (a : Term) :
    (ps.foldl (fun acc p => plus acc (times p.1 p.2)) a).eval m =
      (ps.map (fun p => p.1.eval m * p.2.eval m)).foldl (·+·) (a.eval m) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih,Vm.Execution.plus_eval,
      Vm.Execution.times_eval]

theorem dot_eval (m : Memory) (xs ys : List Term) (hx : 0 < xs.length) (hy : 0 < ys.length) :
    innerProduct (values m xs).toArray (values m ys) = .ok ((dot xs ys).eval m) := by
  rw [innerProduct,List.toList_toArray,values,values,List.zip_map,List.map_map,dot,dot_fold]
  rw [show ((fun (p,s) => p*s) ∘ Prod.map (Term.eval m) (Term.eval m)) =
    (fun p : Term × Term => p.1.eval m * p.2.eval m) by rfl]
  cases xs with
  | nil => simp at hx
  | cons x xs =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      simp only [List.zip_cons_cons,List.map_cons,List.foldl_cons,Term.eval,zero_add]

variable {fc : FieldConsts FrR} {m : Memory} {qs : List FrR} {n : Nat} {x4 : FrR}

theorem vCalc (hfc : fc.numBits = 255) (hq : Table m qs) (hl : n = qs.length)
    (hw : PowerTable m 3 x4) (f : Term) :
    MultiPrepare.vCalc Features.solidity fc qs (f.eval m) x4 =
      .ok ((vTerm n f).eval m) := by
  have hv : values m (qTerms n ++ [f]) = qs ++ [f.eval m] := by
    rw [← hq.values hl]
    simp only [values,List.map_append,List.map_cons,List.map_nil]
  have he := dot_eval m (qTerms n ++ [f]) (weights 3 (n+1))
    (by simp) (by simp [weights])
  rw [hv] at he
  simp only [MultiPrepare.vCalc,show Features.solidity.truncatedChallenges = true from rfl,
    ite_true,hfc,List.size_toArray,List.length_append,List.length_cons,List.length_nil,
    ← hl,hw.weights]
  exact he

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {ms : Array (Msm G)} {xs : Array Point}

theorem collapsed (ms : List (Msm G)) (xs : List Point)
    (h : List.Forall₂ (fun m p => Denotes m (sumPoint ι p)) ms xs) :
    List.Forall₂ (fun m p => Denotes m (sumPoint ι p)) (ms.map MSMKZG.collapse) xs := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha.collapse ih

theorem Relates.final (h : Relates ι ms xs) (f : Nat) :
    List.Forall₂ (fun m p => Denotes m (sumPoint ι p))
      (MultiPrepare.collapseSkip1 ms.toList ++
        [MSMKZG.appendTerm MSMKZG.init 1 (ι.point f) .noLabel])
      (xs.toList ++ [unitPoint f]) := by
  apply List.rel_append
  · unfold Relates at h
    generalize ms.toList = us at h ⊢
    generalize xs.toList = vs at h ⊢
    cases h with
    | nil => exact .nil
    | cons ha ht => exact .cons ha (collapsed _ _ ht)
  · exact .cons (by rw [sumPoint_unit]; exact Denotes.base _ _) .nil

theorem Relates.finalCom (h : Relates ι ms xs) (hfc : fc.numBits = 255)
    (hw : PowerTable ι.scalar 3 x4) (f : Nat) :
    ∃ c, MultiPrepare.finalCom Features.solidity fc ms (ι.point f) x4 = .ok c ∧
      Denotes c (sumPoint ι (finalPoint xs f)) := by
  have hl : ms.size = xs.size := by simpa only [Array.length_toList] using List.Forall₂.length_eq h
  simp only [MultiPrepare.finalCom,show Features.solidity.truncatedChallenges = true from rfl,
    ite_true,hfc,hl,hw.weights]
  refine ⟨_,rfl,inner_msm ?_ _⟩
  rw [List.toList_toArray]
  exact h.final f

omit [Module (ZMod r) (Additive G)] in
theorem mul_swap (a b : G) : a*b = b*a :=
  congrArg Additive.toMul (add_comm (Additive.ofMul a) (Additive.ofMul b))

theorem gsmul_inverse (x : FrR) (Q : G) : gsmul x Q⁻¹ = gsmul (-x) Q := by
  rw [gsmul,gsmul,ofMul_inv,smul_neg,neg_smul]

def correction (x3 v : FrR) (pi generator : G) : Msm G :=
  { scalars := #[x3,v], bases := #[pi,generator⁻¹],
    labels := #[.custom "π",.custom "-G"] }

theorem correction_value (x3 v : FrR) (pi generator : G) :
    Denotes (correction x3 v pi generator)
      (gsmul x3 pi * gsmul (-v) generator) := by
  rw [← gsmul_inverse]
  exact (Denotes.single x3 pi (.custom "π")).append v generator⁻¹ (.custom "-G")

theorem correct_point {c : Msm G} {f : Nat} (generator pi : Nat) (x3 v : Term)
    (h : Denotes c (sumPoint ι (finalPoint xs f))) :
    Denotes (c.addMsm (correction (x3.eval ι.scalar) (v.eval ι.scalar)
      (ι.point pi) (ι.point generator))) (sumPoint ι (rhsPoint xs f generator pi x3 v)) := by
  rw [rhsPoint,sumPoint_append,sumPoint_append,sumPoint_scaled,sumPoint_scaled,
    sumPoint_unit,sumPoint_unit,Term.eval,mul_assoc,mul_swap, mul_assoc]
  exact h.add (correction_value _ _ _ _)

#assert_axioms vCalc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relates.finalCom [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct_point [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
