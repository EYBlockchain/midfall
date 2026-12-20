import Midfall.Compiler.Weights.Records
import Midfall.Compiler.Weights.Public
import Midfall.Compiler.Weights.Fixed

/-! The memory model's omitted words and every record boundary are
consequences of the *executed* reader. There are no auxiliary assumptions
on a successful trace's shape or contents. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.LoweringV3 (tmReadN_size parseTrace_shapes chunkedOf)
open Midfall.LoweringV3.TranscriptRows (rotBounds_zero readAlgebraOneInstanceQuery)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
open NativeSchedule (Rows permCount singleton_mapM helperCounts rows_of_parse_read)

variable {G : Type} {vk : VerifyingKey FrR G} {g1 : G1Codec G} {xc : G} {inst : Array FrR}
    {tr : Trace G} {alg : Algebra G} {t t₁ t' : Transcript}

structure RowsRead (vk : VerifyingKey FrR G) (inst : Array FrR) (n : Nat)
    (alg : Algebra G) : Prop where
  splitting : alg.splittingFactor = powVartime alg.x (vk.n - 1)
  xn : alg.xn = alg.splittingFactor * alg.x
  instWidth : (atTrace alg).inst.length = vk.cs.instanceQueries.size
  advWidth : (atTrace alg).advice.length = vk.cs.adviceQueries.size
  fixedWidth : (atTrace alg).fixed.length = vk.cs.fixedQueries.size
  sets : (atTrace alg).sets.map (fun z => (setWords z).length) =
    (List.range n).map (setWidth n)
  publicValues : publicEntries vk.cs (atTrace alg) =
    List.replicate (PublicCount vk.cs) (publicValue vk alg.x alg.xn inst)
  simple : selectors vk.cs (atTrace alg) = List.replicate (SelectorCount vk.cs) 1

set_option maxHeartbeats 1500000 in
theorem read_rows {pc : Permutation.Committed G} {ls : Array (Array (Logup.Committed G))}
    {ts : Array (Array (Trash.Committed G))}
    (hc : Readable vk.cs) (hn : inst.size < 2^31)
    (h : (Verifier.readAlgebra g1 Features.solidity vk #[pc] ls ts 1 1
      #[#[inst]]).run t = .ok (alg,t')) :
    RowsRead vk inst pc.permutationProductCommitments.size alg := by
  unfold Verifier.readAlgebra at h
  obtain ⟨_, _, _, h1⟩ := run_bind_ok h
  obtain ⟨x, _, _, h2⟩ := run_bind_ok h1
  dsimp only at h2
  rw [rotBounds_zero _ (fun q hq => (hc.2.1 q hq).2)] at h2
  obtain ⟨_, _, hmin, h3⟩ := run_bind_ok h2
  cases hmin
  obtain ⟨_, _, hi, h4⟩ := run_bind_ok h3
  obtain ⟨_, _, ha, h5⟩ := run_bind_ok h4
  obtain ⟨_, _, hf, h6⟩ := run_bind_ok h5
  obtain ⟨_, _, _, h7⟩ := run_bind_ok h6
  obtain ⟨_, _, hp, h8⟩ := run_bind_ok h7
  obtain ⟨_, _, _, h9⟩ := run_bind_ok h8
  obtain ⟨_, _, _, h10⟩ := run_bind_ok h9
  cases h10
  obtain ⟨_, _, _, rfl, hi'⟩ := singleton_mapM (x := #[inst]) hi
  obtain ⟨_, _, _, rfl, ha'⟩ := singleton_mapM (x := 0) ha
  obtain ⟨_, _, _, rfl, hp'⟩ := singleton_mapM (x := pc) hp
  dsimp only at hi'
  rw [native_window _ hn] at hi'
  obtain ⟨hil,hiu⟩ := public_rows (vk := vk) (inst := inst) (x := x)
    (xn := powVartime x (vk.n-1) * x) hc.2.1 hi'
  obtain ⟨hfl,hfu,_⟩ := fixed_rows hc hf
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [atTrace] using hil
  · simpa [atTrace] using tmReadN_size _ _ ha'
  · exact Array.length_toList.trans hfl
  · simpa [atTrace] using permutation_widths hp'
  · simpa [atTrace, publicEntries, PublicCount] using hiu
  · exact hfu

theorem read_rows_of_trace
    (hc : Readable vk.cs) (hn : inst.size < 2^31)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t')) :
    RowsRead vk inst (permCount vk) alg := by
  obtain ⟨hp,hpc,_⟩ := parseTrace_shapes _ _ _ _ _ hparse
  obtain ⟨pc,hps⟩ := Array.size_eq_one_iff.mp hp
  have hc' : pc.permutationProductCommitments.size = permCount vk :=
    hpc pc (by rw [hps]; simp)
  rw [← hc']
  rw [hps] at hread
  exact read_rows hc hn hread

theorem trace_shape {chunks : List (LogupChunkedArgument FrR)}
    (rows : Rows vk (permCount vk) (chunks.map LogupChunkedArgument.numChunks) alg)
    (read : RowsRead vk inst (permCount vk) alg) :
    shape (atTrace alg) = profile vk chunks := by
  obtain ⟨le,hl,hcounts,hhelp⟩ := rows.lookup
  obtain ⟨te,ht,hsize⟩ := rows.trash
  have he : (atTrace alg).lookups.map (fun e => (lookupWords e).length) =
      chunks.map (fun c => c.numChunks + 3) := by
    have hm := congrArg (List.map (fun n => n + 3)) hcounts
    simp [atTrace, helperCounts, hl, lookupWords, Function.comp_def, Nat.add_assoc] at hm ⊢
    rw [← hm, List.map_inj_left]
    exact fun e h => congrArg (· + 3) (hhelp e h)
  have hte : (atTrace alg).trash.length = vk.cs.trashcans.size := by
    simp [atTrace, ht, hsize]
  have hsig : (atTrace alg).sigma.length = vk.permutation.commitments.size :=
    Array.length_toList.trans rows.sigma
  rw [shape, read.instWidth, read.advWidth, read.fixedWidth, hsig, read.sets, he, hte]
  rfl

#assert_axioms read_rows_of_trace [propext, Classical.choice, Quot.sound] native []
#assert_axioms trace_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

