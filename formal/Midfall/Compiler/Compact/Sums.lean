import Midfall.Compiler.DirectPlan

/-! The original SRS check materializes every accumulated power by repeated
list append. The generator only observes the two group results and length.
A single traversal gives the identical results for any basis. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified


structure Sums (G : Type) where
  baseSum : G
  tauSum : G

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

structure Sums.Matches (a : Sums G) (xs : List G) (ω : FrR) : Prop where
  base : xs.foldl (· * ·) 1 = a.baseSum
  tau : srsTauCommitment xs ω = a.tauSum

private def powers (ω : FrR) (n : Nat) : FrR × List FrR :=
  (List.range n).foldl (fun st _ => (st.1 * ω, st.2 ++ [st.1])) (1,[])

private theorem step (ω : FrR) (n : Nat) :
    powers ω (n+1) = ((powers ω n).1 * ω, (powers ω n).2 ++ [(powers ω n).1]) := by
  rw [powers,List.range_succ,List.foldl_append]
  rfl

private theorem head_power (ω : FrR) (n : Nat) : (powers ω n).1 = ω^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [step,pow_succ]; exact congrArg (· * ω) ih

theorem omega_succ (ω : FrR) (n : Nat) :
    omegaPowers ω (n+1) = omegaPowers ω n ++ [ω^n] := by
  change (powers ω (n+1)).2 = (powers ω n).2 ++ [ω^n]
  rw [step]
  simp only [head_power]

theorem omega_length (ω : FrR) (n : Nat) : (omegaPowers ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [omega_succ,List.length_append,ih,List.length_singleton]

theorem tau_snoc (xs : List G) (g : G) (ω : FrR) :
    srsTauCommitment (xs ++ [g]) ω = srsTauCommitment xs ω * gsmul (ω^xs.length) g := by
  unfold srsTauCommitment
  rw [List.length_append,List.length_singleton,omega_succ,
    List.zip_append (omega_length ω xs.length),List.foldl_append]
  rfl

theorem tau_single (g : G) (ω : FrR) : srsTauCommitment [g] ω = g := by
  rw [show [g] = [] ++ [g] from rfl,tau_snoc,List.length_nil,pow_zero,gsmul_one]
  exact one_mul g

def gather (ω : FrR) (xs : List G) : FrR × Sums G :=
  xs.foldl (fun (w,a) x => (w * ω,⟨a.baseSum * x,a.tauSum * gsmul w x⟩)) (1,⟨1,1⟩)

def summarize (xs : List G) (ω : FrR) := (gather ω xs).2

theorem gather_eq (ω : FrR) (xs : List G) :
    gather ω xs = (ω^xs.length,⟨xs.foldl (· * ·) 1,srsTauCommitment xs ω⟩) := by
  induction xs using List.reverseRecOn with
  | nil => rw [List.length_nil,pow_zero]; rfl
  | append_singleton xs g ih =>
    rw [gather,List.foldl_append,← gather,ih,tau_snoc,List.length_append,List.length_singleton,
      pow_succ,List.foldl_append]
    rfl

theorem summarize_ok (xs : List G) (ω : FrR) : (summarize xs ω).Matches xs ω := by
  rw [summarize,gather_eq]
  exact ⟨rfl,rfl⟩

#assert_axioms tau_snoc [propext, Classical.choice, Quot.sound] native []
#assert_axioms tau_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms gather_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms summarize_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact

