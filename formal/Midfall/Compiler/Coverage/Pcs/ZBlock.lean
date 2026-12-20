import Midfall.Compiler.Coverage.Pcs.Concat
import Midfall.Compiler.Coverage.Pcs.Pass

/-! The generator and native permutation schedules differ by deferral of last rows. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {is : List Nat}


def leading (s : Streams) : List PcsQuerySource :=
  s.adviceQ.map PcsQuerySource.advice ++ s.committed.map PcsQuerySource.committedInstance

def trailing (s : Streams) : List PcsQuerySource :=
  (s.indexed.map lSources).flatten ++ (List.range s.trash).map PcsQuerySource.trash ++
    s.ordinary.map PcsQuerySource.fixed ++ s.columns.map PcsQuerySource.permutationCommon ++
    [PcsQuerySource.linearization]

def pair (i : Nat) : List PcsQuerySource := [.permutationZ i .cur,.permutationZ i .next]
def extra (s : Streams) (i : Nat) : List PcsQuerySource :=
  if i + 1 != s.sets then [.permutationZ i .last] else []

def block (s : Streams) (is : List Nat) := is.flatMap s.zSources
def swept (s : Streams) (is : List Nat) := is.flatMap pair ++ (is.flatMap (extra s)).reverse

theorem layout (s : Streams) : s.pcs = leading s ++ block s (List.range s.sets) ++ trailing s := by
  simp only [pcs,leading,block,trailing,List.flatMap_def,List.append_assoc]

theorem z_only (s : Streams) (is : List Nat) :
    ∀ x ∈ block s is, isPermutationZSource x = true := by
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  simp only [zSources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl|rfl)|hi
  · rfl
  · rfl
  split at hi <;> simp at hi
  subst x
  rfl

theorem z_before (s : Streams) : ∀ x ∈ leading s, isPermutationZSource x = false := by
  intro x hx
  cases x <;> first | rfl | simp [leading] at hx

theorem z_after (s : Streams) : ∀ x ∈ trailing s, isPermutationZSource x = false := by
  intro x hx
  cases x <;> first | rfl | simp [trailing,lSources] at hx

theorem partition (s : Streams) (is : List Nat) :
    (block s is).filter permZIsCurOrNext ++ ((block s is).filter permZIsLast).reverse = swept s is := by
  have parts : (block s is).filter permZIsCurOrNext = is.flatMap pair ∧
      (block s is).filter permZIsLast = is.flatMap (extra s) := by
    induction is with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is ih =>
      have ha : (s.zSources i).filter permZIsCurOrNext = pair i ∧
          (s.zSources i).filter permZIsLast = extra s i := by
        unfold zSources extra; split <;> exact ⟨rfl,rfl⟩
      unfold block at *
      rw [List.flatMap_cons,List.filter_append,List.filter_append,ha.1,ha.2,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  rw [parts.1,parts.2]; rfl

theorem rearrange (s : Streams) (is : List Nat) : (swept s is).Perm (block s is) := by
  have h : (block s is).Perm (is.flatMap pair ++ is.flatMap (extra s)) := by
    induction is with
    | nil => exact .refl _
    | cons i is ih =>
      change ((pair i ++ extra s i) ++ block s is).Perm
        ((pair i ++ is.flatMap pair) ++ (extra s i ++ is.flatMap (extra s)))
      simp only [List.append_assoc]
      apply List.Perm.append_left
      exact (ih.append_left _).trans (List.perm_append_comm_assoc ..)
  exact (List.Perm.append_left _ (List.reverse_perm _)).trans h.symm

structure ZData (s : Streams) (f : PcsQuerySource → Query) where
  atZ : Nat → EcPoint
  disjoint : ((List.range s.sets).map atZ).Nodup
  head : ∀ i < s.sets, site (f (.permutationZ i .cur)) = (atZ i,0)
  next : ∀ i < s.sets, site (f (.permutationZ i .next)) = (atZ i,1)
  last : ∀ i, i + 1 < s.sets → site (f (.permutationZ i .last)) = (atZ i,s.rotation)

end Pcs


#assert_axioms Pcs.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.z_only [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.z_before [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.z_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.partition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.rearrange [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
