import Midfall.Compiler.Weights.Reader

/-! Correspondence of every input word at the algebra boundary, before
either quotient implementation writes its scratch region. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (heap)
open Direct.Structured
open NativeSchedule (evalCount permCount)

variable {G A C : Type} {vk : VerifyingKey FrR G} {l : Vm.Plan} {B : Bindings}
    {tr : Trace G} {alg : Algebra G} {inst : Array FrR} {s : EvmState}

private theorem stream_length (cs : ConstraintSystem FrR) {a : Openings A} {b : Openings C}
    (hi : a.inst.length = cs.instanceQueries.size)
    (hf : a.fixed.length = cs.fixedQueries.size)
    (he : shape a = shape b) : (stream cs a).length = (stream cs b).length := by
  have hii := congrArg Shape.inst he
  have hff := congrArg Shape.fixed he
  have haa := congrArg Shape.advice he
  have hss := congrArg Shape.sigma he
  have hpp := congrArg Shape.sets he
  have hll := congrArg Shape.lookups he
  have htt := congrArg Shape.trash he
  dsimp only [shape] at hii hff haa hss hpp hll htt
  rw [← Array.length_toList] at hi hf
  have hb := hii.symm.trans hi
  have hbf := hff.symm.trans hf
  simp only [stream, List.length_append, List.length_map, List.length_flatMap,
    restrict_length _ hi, restrict_length _ hf, restrict_length _ hb, restrict_length _ hbf,
    haa, hss, hpp, hll, htt]

theorem evaluations_length (h : Locations vk l B)
    (hr : RowsRead vk inst (permCount vk) alg)
    (he : shape (atTrace alg) = shape (atImage vk.cs B.input)) :
    (evaluations vk alg).length = evalCount vk := by
  rw [evaluations, stream_length vk.cs hr.instWidth hr.fixedWidth he, h.2.1]
  simp [spills, blockPointers]

theorem AlgebraMemory.openings (mem : AlgebraMemory vk l tr alg inst s)
    (h : Locations vk l B)
    (hr : RowsRead vk inst (permCount vk) alg)
    (he : shape (atTrace alg) = shape (atImage vk.cs B.input)) :
    evaluate (memory s) (atImage vk.cs B.input) = atTrace alg := by
  symm
  refine stream_inj vk.cs hr.instWidth hr.fixedWidth (by rw [shape_evaluate, he]) ?_ ?_ ?_
  · rw [stream_evaluate, h.2.1]
    exact (block_read mem.evals (evaluations_length h hr he).symm).symm
  · rw [public_evaluate, h.2.2.2.1, List.map_replicate, load_eval,
      memory_read mem.publicEval, hr.publicValues]
  · rw [selectors_evaluate, h.2.2.1, List.map_replicate, hr.simple]
    rfl

private theorem canonical {p : Nat} {x : FrR} (h : heap s p = frWord x) :
    heap s p = frWord (memory s 0 p) := by rw [memory_read h, h]

theorem AlgebraMemory.reads (mem : AlgebraMemory vk l tr alg inst s)
    (h : Locations vk l B) (hlen : (evaluations vk alg).length = evalCount vk) :
    Reads B (memory s) s := by
  intro p hp
  obtain ⟨_,_,hl,hb,h0⟩ := mem.lagrange
  have hm := h.2.2.2.2 p hp
  simp only [sourcePointers, scalarPointers, List.mem_cons, List.mem_append, List.not_mem_nil,
    or_false, or_assoc] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm
  · exact canonical mem.publicEval
  · exact canonical mem.x
  · exact canonical mem.xn
  · exact canonical mem.beta
  · exact canonical mem.gamma
  · exact canonical mem.theta
  · exact canonical mem.trash
  · exact canonical hl
  · exact canonical hb
  · exact canonical h0
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have hi' : i < (evaluations vk alg).length := hlen.symm ▸ List.mem_range.mp hi
  exact canonical (mem.evals i _ (List.getElem?_eq_getElem hi'))

structure ScalarAgreement (I : Inputs) (m : Memory) (vk : VerifyingKey FrR G)
    (tr : Trace G) (alg : Algebra G) : Prop where
  x : I.x.eval m = alg.x
  xn : I.xn.eval m = alg.xn
  beta : I.beta.eval m = tr.beta
  gamma : I.gamma.eval m = tr.gamma
  theta : I.theta.eval m = tr.theta
  trash : I.trash.eval m = tr.trashChallenge
  tri : lagrangeTriple vk (I.x.eval m) (I.xn.eval m) = .ok (I.lagrange m)

theorem AlgebraMemory.scalar_agreement (mem : AlgebraMemory vk l tr alg inst s)
    (h : Locations vk l B) : ScalarAgreement B.input (memory s) vk tr alg := by
  have he := h.1
  simp only [scalars, scalarPointers, List.map_cons, List.map_nil, List.cons.injEq] at he
  obtain ⟨hx,hn,hb,hg,ht,hr,hl,hbl,h0,_⟩ := he
  obtain ⟨_,htri,hlast,hblind,hzero⟩ := mem.lagrange
  constructor
  · rw [hx, load_eval, memory_read mem.x]
  · rw [hn, load_eval, memory_read mem.xn]
  · rw [hb, load_eval, memory_read mem.beta]
  · rw [hg, load_eval, memory_read mem.gamma]
  · rw [ht, load_eval, memory_read mem.theta]
  · rw [hr, load_eval, memory_read mem.trash]
  · simp only [hx, hn, load_eval, memory_read mem.x, memory_read mem.xn, htri, Inputs.lagrange,
      hl, hbl, h0, memory_read hlast, memory_read hblind, memory_read hzero]

#assert_axioms evaluations_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms AlgebraMemory.openings [propext, Classical.choice, Quot.sound] native []
#assert_axioms AlgebraMemory.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms AlgebraMemory.scalar_agreement [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

