import Midfall.Compiler.Coverage.Flow.Addresses

/-! Closed forms for all generator point iterators, including nested lookup rows. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Layout (atOffset)
open PlanNew (pn)
open Allocation (result helperPoints)

def concrete (a : Nat) : EcPoint := EcPoint.fromPtr (atOffset a)
def ecRange (a n : Nat) := (List.range n).map (fun i => concrete (a+128*i))

def ecRows : Nat → List Nat → List (List EcPoint)
  | _,[] => []
  | a,n::cs => ecRange a n :: ecRows (a+128*n) cs

theorem concrete_inj : Function.Injective concrete := by
  intro a b h
  have h' := congrArg (fun q => pn q.base) h
  change pn (atOffset a) = pn (atOffset b) at h'
  rwa [pn_offset,pn_offset] at h'

theorem ecRange_add (a m n : Nat) :
    ecRange a (m+n) = ecRange a m ++ ecRange (a+128*m) n := by
  simp only [ecRange,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change concrete (a+128*(m+i)) = concrete (a+128*m+128*i)
  rw [Nat.mul_add,← Nat.add_assoc]

theorem ecRange_nodup (a n : Nat) : (ecRange a n).Nodup :=
  List.nodup_range.map (fun {_ _} h => by have := concrete_inj h; omega)

theorem ecRange_lt {p a n : Nat} : concrete p ∈ ecRange a n ↔
    ∃ i, i < n ∧ a+128*i = p := by simp [ecRange,concrete_inj.eq_iff]

theorem ecRange_get (a n i : Nat) :
    (ecRange a n)[i]? = if i < n then some (concrete (a+128*i)) else none := by
  by_cases h : i < n <;> simp [ecRange,h]

theorem ecRows_flatten (a : Nat) (cs : List Nat) :
    (ecRows a cs).flatten = ecRange a cs.sum := by
  induction cs generalizing a with
  | nil => rfl
  | cons n cs ih => rw [ecRows,List.flatten_cons,ih,List.sum_cons,ecRange_add]

theorem ecRows_get (a i : Nat) (cs : List Nat) :
    (ecRows a cs)[i]? = cs[i]?.map (ecRange (a+128*(cs.take i).sum)) := by
  induction cs generalizing a i with
  | nil => simp [ecRows]
  | cons n cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [ecRows,List.getElem?_cons_succ,ih,List.take_succ_cons,List.sum_cons,
        Nat.mul_add,← Nat.add_assoc]

theorem points_offset (a n : Nat) : Allocation.points (atOffset a) n = ecRange a n := by
  change (List.range n).map (fun i => EcPoint.fromPtr ((atOffset a).add (g1WordsCount*i))) = _
  simp only [offset_points,ecRange,concrete]

private theorem helper_fold (a : Nat) (cs : List Nat) (rows : List (List EcPoint)) :
    (cs.foldl (fun st n =>
      (st.1.add (g1WordsCount * n),st.2 ++ [Allocation.points st.1 n])) (atOffset a,rows)).2 =
      rows ++ ecRows a cs := by
  induction cs generalizing a rows with
  | nil => simp [ecRows]
  | cons n cs ih =>
    rw [List.foldl_cons,offset_points,points_offset,ih,ecRows,List.append_assoc,List.singleton_append]

theorem helper_offset (a : Nat) (cs : List Nat) :
    helperPoints cs (atOffset a) = ecRows a cs :=
  helper_fold a cs []

variable {s : Streams} {n k v t a : Nat} {key : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}

theorem fixed_base (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    Allocation.position key m = atOffset (v + key.constants.length*32) := by
  rw [Allocation.position,h.vk,offset_add]

theorem sigma_base (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    Allocation.sigma key m = atOffset (v + key.constants.length*32 + 128*key.fixedComms.length) := by
  rw [Allocation.sigma,fixed_base h,offset_points]

theorem fixed_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).fixedComms = ecRange (v + key.constants.length*32) s.fixed := by
  change Allocation.points _ _ = _
  rw [fixed_base h,points_offset]

theorem sigma_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).permutationComms.map Prod.snd =
      ecRange (v + key.constants.length*32 + 128*key.fixedComms.length) s.columns.length := by
  change (s.columns.zip (Allocation.points (Allocation.sigma key m) s.columns.length)).map
    Prod.snd = _
  rw [sigma_base h,points_offset,List.map_snd_zip (by simp [ecRange])]

theorem advice_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).adviceComms = ecRange a s.adv := by
  simp only [result,h.comms,offset_points,ecRange,concrete]

theorem mult_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).lookupMComms = ecRange (a+128*s.adv) s.chunks.length := by
  simp only [result,h.lookupMComms,points_offset]

theorem perm_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).permutationZComms =
      ecRange (a+128*s.adv+128*s.chunks.length) s.sets := by
  simp only [result,h.permZComms,points_offset]

theorem lookup_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).lookupHelperComms =
      ecRows (a+128*s.adv+128*s.chunks.length+128*s.sets) s.chunks := by
  simp only [result,h.lookupHelperComms,helper_offset]

theorem product_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).lookupZComms =
      ecRange (a+128*s.adv+128*s.chunks.length+128*s.sets+128*s.chunks.sum) s.chunks.length := by
  simp only [result,h.lookupZComms,points_offset]

theorem trash_points (h : Addresses s m v t a) (key : Halo2VerifyingKey) :
    (result s key m).trashcanComms =
      ecRange (a+128*s.adv+128*s.chunks.length+128*s.sets+128*s.chunks.sum+
        128*s.chunks.length) s.trash := by
  simp only [result,h.trashcanComms,points_offset]

#assert_axioms lookup_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms sigma_points [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
