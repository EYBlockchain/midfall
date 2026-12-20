import Midfall.Compiler.Coverage.Streams

/-! Total lengths including the missing final permutation rotation and final PCS query. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator

namespace Streams
variable (s : Streams)

theorem indexed_len : s.indexed.length = s.chunks.length := by simp [indexed]

theorem indexed_fst : s.indexed.map Prod.fst = List.range s.chunks.length :=
  List.map_fst_zip (by simp)

theorem indexed_snd : s.indexed.map Prod.snd = s.chunks :=
  List.map_snd_zip (by simp)

def zCount (n : Nat) := if n == 0 then 0 else 3 * n - 1

theorem z_count {α : Type} (f : Nat → List α) (n : Nat)
    (len : ∀ i, (f i).length = if i + 1 != n then 3 else 2) :
    ((List.range n).map f).flatten.length = zCount n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : ((List.range n).map f).flatten.length = 3 * n := by
      rw [List.length_flatten,List.map_map]
      have eq : (List.range n).map (List.length ∘ f) = (List.range n).map fun _ => 3 := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        simp [Function.comp,len,Nat.ne_of_lt hi]
      rw [eq,List.map_const',List.length_range,List.sum_replicate,smul_eq_mul,mul_comm]
    rw [List.range_succ,List.map_append,List.flatten_append,List.length_append,h]
    simp [len,zCount]; omega

theorem lookup_count {α : Type} (f : Nat × Nat → List α)
    (len : ∀ p, (f p).length = p.2 + 3) :
    (s.indexed.map f).flatten.length = s.chunks.sum + 3 * s.chunks.length := by
  rw [List.length_flatten,List.map_map]
  have eq : List.length ∘ f = fun (p : Nat × Nat) => p.2 + 3 := funext len
  rw [eq,List.sum_map_add,indexed_snd,List.map_const',indexed_len,List.sum_replicate,smul_eq_mul,
    mul_comm s.chunks.length]

theorem z_reads :
    ((List.range s.sets).map s.zReads).flatten.length = zCount s.sets := by
  apply z_count
  intro i; unfold zReads; split <;> rfl

theorem z_sources :
    ((List.range s.sets).map s.zSources).flatten.length = zCount s.sets := by
  apply z_count
  intro i; unfold zSources; split <;> rfl

theorem lookup_reads :
    (s.indexed.map lReads).flatten.length = s.chunks.sum + 3 * s.chunks.length := by
  exact s.lookup_count lReads (fun p => by simp [lReads])

theorem lookup_sources :
    (s.indexed.map lSources).flatten.length = s.chunks.sum + 3 * s.chunks.length := by
  exact s.lookup_count lSources (fun p => by simp [lSources])

theorem length_evals :
    s.evals.length = s.committed.length + s.adviceQ.length + s.ordinary.length +
      s.columns.length + zCount s.sets + (s.chunks.sum + 3 * s.chunks.length) + s.trash := by
  simp only [evals,List.length_append,List.length_map,List.length_range,z_reads,lookup_reads]

theorem length_pcs : s.pcs.length = s.evals.length + 1 := by
  simp only [pcs,List.length_append,List.length_map,List.length_range,z_sources,lookup_sources,
    length_evals,List.length_cons,List.length_nil]
  omega

end Streams


#assert_axioms Streams.indexed_len [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.indexed_fst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.indexed_snd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.z_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.lookup_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.z_reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.z_sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.lookup_reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.lookup_sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.length_evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Streams.length_pcs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
