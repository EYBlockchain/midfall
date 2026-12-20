import Midfall.Compiler.Weights.Correspondence

/-! A single native interface for both quotient backends. The right-hand
side of the equality is exactly the call in Verifier.linearize, with
its original arrays and all error cases intact. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics.EVM
open Direct.Structured
open NativeSchedule (evalCount permCount Rows rows_of_parse_read)

variable {G : Type} {vk : VerifyingKey FrR G} {l : Vm.Plan} {B : Bindings}
    {tr : Trace G} {alg : Algebra G} {inst : Array FrR} {s : EvmState}
    {delta : FrR} {g1 : G1Codec G} {xc : G} {t t₁ t' : Transcript}

def identities (delta : FrR) (vk : VerifyingKey FrR G) (tr : Trace G) (alg : Algebra G) :=
  partiallyEvaluateIdentities delta vk alg.fixedEvals alg.instanceEvals alg.adviceEvals
    (alg.permutationsEvaluated.map fun e => e.sets)
    (alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated)
    (alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated)
    alg.permutationsCommon alg.x alg.xn tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges

theorem native_image {I : Inputs} {m : Memory} {n : Nat} {helpers : List Nat}
    (rows : Rows vk n helpers alg)
    (hd : I.delta = delta) (hc : vk.cs.numChallenges = 0) (htr : tr.challenges = #[])
    (sc : ScalarAgreement I m vk tr alg)
    (he : evaluate m (atImage vk.cs I) = atTrace alg) :
    Direct.native vk (I.args m) (I.values vk.cs m) = identities delta vk tr alg := by
  obtain ⟨ie,hi⟩ := rows.inst
  obtain ⟨ae,ha⟩ := rows.adv
  obtain ⟨pe,hp,_⟩ := rows.perm
  obtain ⟨le,hl,_⟩ := rows.lookup
  obtain ⟨te,ht,_⟩ := rows.trash
  have hch : (I.queries vk.cs).challenges.map (Term.eval m) = tr.challenges := by
    rw [htr]
    apply Array.eq_empty_of_size_eq_zero
    simp [Inputs.queries, hc]
  simp [evaluate, atImage, atTrace, hi, ha, hp, hl, ht] at he
  simp only [← Array.toList_map, Array.toList_inj] at he
  obtain ⟨hi',ha',hf',hs',hp',hl',ht'⟩ := he
  simp only [Direct.native, Inputs.args, queries_correct, evalValues, identities,
    hd, sc.x, sc.xn, sc.beta, sc.gamma, sc.theta, sc.trash,
    hch, hi, ha, hp, hl, ht, hi', ha', hf', hs', hp', hl', ht']
  simp

structure Linked (vk : VerifyingKey FrR G) (delta : FrR) (B : Bindings)
    (tr : Trace G) (alg : Algebra G) (s : EvmState) : Prop where
  reads : Reads B (memory s) s
  scalars : ScalarAgreement B.input (memory s) vk tr alg
  openings : evaluate (memory s) (atImage vk.cs B.input) = atTrace alg
  length : (evaluations vk alg).length = evalCount vk
  native : Direct.native vk (B.input.args (memory s)) (B.input.values vk.cs (memory s)) =
    identities delta vk tr alg

theorem AlgebraMemory.link (mem : AlgebraMemory vk l tr alg inst s)
    (hb : bindings vk delta l = some B) (hok : check vk l B = true) (hn : inst.size < 2^31)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t')) :
    Linked vk delta B tr alg s := by
  obtain ⟨chunks,hchunks,hc,hl,hs⟩ := check_ok hok
  have rows := rows_of_parse_read g1 vk xc inst hchunks hparse hread
  have read := read_rows_of_trace hc hn hparse hread
  have he := (trace_shape rows read).trans hs.symm
  have ho := mem.openings hl read he
  have hlen := evaluations_length hl read he
  have sc := mem.scalar_agreement hl
  exact ⟨mem.reads hl hlen, sc, ho, hlen,
    native_image rows (bindings_read hb).2 hc.1 (no_challenges hc.1 hparse) sc ho⟩

#assert_axioms native_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms AlgebraMemory.link [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

