import Midfall.Compiler.Coverage.Flow.EcPoints

/-! Injective KZG commitment addresses across fixed, dynamic, and symbolic locations. -/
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

open Layout (atOffset allocated)
open Allocation (result)

def commitments (d : Data) : List EcPoint :=
  d.fixedComms ++ d.permutationComms.map Prod.snd ++ d.adviceComms ++
    d.committedInstanceComms ++ d.permutationZComms ++ d.lookupMComms ++
    d.lookupHelperComms.flatten ++ d.lookupZComms ++ d.trashcanComms ++ [d.computedQuotientComm]

def symbolic (x : String) := EcPoint.new (ptrMemory (valueFromStr x))

theorem not_concrete (x : String) (a n : Nat) : symbolic x ∉ ecRange a n := by
  intro hx
  obtain ⟨i,_,he⟩ := List.mem_map.mp hx
  have := congrArg (fun q => q.base.value) he
  cases this

theorem ecRange_nodup_pair {a m b n : Nat} (h : a+128*m ≤ b) :
    (ecRange a m ++ ecRange b n).Nodup := by
  refine List.nodup_append.mpr ⟨ecRange_nodup _ _,ecRange_nodup _ _,?_⟩
  intro x hx y hy e
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  have := concrete_inj e
  rw [List.mem_range] at hi
  omega

theorem ecRange_nodup_full {a m b n : Nat} (h : a+128*m ≤ b) :
    (symbolic "G1_IDENTITY_MPTR" :: symbolic "QUOTIENT_MPTR" ::
      (ecRange a m ++ ecRange b n)).Nodup := by
  have hs : symbolic "G1_IDENTITY_MPTR" ≠ symbolic "QUOTIENT_MPTR" := by
    intro he
    have hh := congrArg (fun q => q.base.value) he
    change Value.identifier "G1_IDENTITY_MPTR" 0 = Value.identifier "QUOTIENT_MPTR" 0 at hh
    simp at hh
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_concrete,hs,
    or_self,not_false_eq_true,true_and]
  exact ecRange_nodup_pair h

private theorem reorder {α : Type} (f s a c m l h z t : List α) (q : α) :
    (c ++ [q] ++ ((f ++ s) ++ (a ++ l ++ m ++ h ++ z ++ t))).Perm
      (f ++ s ++ a ++ c ++ m ++ l ++ h ++ z ++ t ++ [q]) := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_append]
  omega

def freePoints (s : Streams) :=
  s.adv + s.chunks.length + s.sets + s.chunks.sum + s.chunks.length + s.trash

theorem ec_sorted {s : Streams} {m : VerifierMemoryLayout} {t a v : Nat}
    (h : Addresses s m v t a) (key : Halo2VerifyingKey) (hf : key.fixedComms.length = s.fixed) :
    (symbolic "G1_IDENTITY_MPTR" :: symbolic "QUOTIENT_MPTR" ::
      (ecRange (v+key.constants.length*32) (s.fixed+s.columns.length) ++ ecRange a (freePoints s))).Perm
      (commitments (result s key m)) := by
  apply List.Perm.trans _ (reorder ..)
  rw [fixed_points h,sigma_points h,advice_points h,mult_points h,perm_points h,
    lookup_points h,ecRows_flatten,product_points h,trash_points h,hf]
  rw [freePoints,ecRange_add,ecRange_add,ecRange_add,ecRange_add,ecRange_add,ecRange_add]
  simp only [Nat.mul_add,← Nat.add_assoc]
  exact List.Perm.refl _

theorem ec_nodup (s : Streams) (n k : Nat) (key : Halo2VerifyingKey)
    (v : Nat) (cfg : VerifierMemoryLayoutConfig)
    (hf : key.fixedComms.length = s.fixed)
    (hs : v + key.constants.length*32 + 128*s.fixed + 128*s.columns.length ≤ v + key.len) :
    (commitments (result s key (allocated s n k key v cfg))).Nodup := by
  apply (ec_sorted (addresses s n k key v cfg) key hf).nodup
  have h1 := base_le v key.len
  have h2 := advice_le (thetaBase v key.len) s.evals.length
  exact ecRange_nodup_full (by omega)

theorem ec_nodup_of_counts (s : Streams) (n k : Nat) (key : Halo2VerifyingKey)
    (v : Nat) (cfg : VerifierMemoryLayoutConfig)
    (hf : key.fixedComms.length = s.fixed)
    (hp : key.permutationComms.length = s.columns.length) :
    (commitments (result s key (allocated s n k key v cfg))).Nodup := by
  apply ec_nodup _ _ _ _ _ _ hf
  rw [Halo2VerifyingKey.len,hf,hp]
  omega

#assert_axioms ec_nodup_of_counts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
