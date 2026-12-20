import Midfall.Compiler.Coverage.SyntaxTwoLeafChallenge
import Midfall.Compiler.Coverage.SyntaxTwoLeafWitness
import Midfall.Compiler.Coverage.SyntaxStageReachArrivalOutcome
import Midfall.Compiler.Coverage.SyntaxStageReachArrivalExternal

/-! Recover both decoded calls and their native pairing operands on the same generated build. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)
open Midfall.LoweringW (accFinalCheck)
open Invocation.Arrival (Packet Path)
open WidenedWitness (Replay context)
variable {b : Bool} {t : Decider.Target} {d : Guard} {job : Decider.Build}
  {fuel : Nat} {ver : Source.Verifier} {V : Parser.Concrete} {s u v : EvmState}

theorem carry (h : Decider.Built fuel (model t) t job ver) :
    Decider.Carried (model t) job.bundle 4 := by
  rcases h.stages.last with ⟨bad,_⟩|⟨i,hi⟩
  · have eq := (committed t).2.2.2.symm.trans bad
    cases eq
  · have eq : i = 4 := by
      have hw : i + 12 = 16 := hi.length
      omega
    subst i
    exact hi

theorem Outer.packet (e : Outer t b d)
    (h : Decider.Built fuel (model t) t job ver)
    (r : Replay fuel (model t) t job (sample true) (sample false)) :
    ∃ ms, Packet (model t) job.bundle (calldata b) 4 ms
      ((instances b).map frWord) (instances b) d := by
  have hc := r.backend.codec.toG1CodecLaws
  have he := encoded r.generated b
  obtain ⟨ms,hw,hd,hi⟩ := decode_of_encoding (job.render (model t)) h.engine.wire hc (arity b t) he
  have w : ((instances b).toList.map frWord).toArray = (instances b).map frWord := by
    apply Array.toList_inj.mp
    simp
  rw [w] at hd hi
  refine ⟨ms,h.method_of_encoding hc he,⟨hd,hi⟩,?_,carry h,carried b,decoded b⟩
  exact (Decider.prepare_messages (gi := model t) (u := instances b)
    hc.compressedRoundtrip hw).symm.trans e.read

theorem Outer.decision (e : Outer t b d) (job : Decider.Build) :
    accFinalCheck (job.render (model t)) keccak256 ((instances b).map frWord) d = b :=
  (Decider.agrees (model t) job.out _ d).symm.trans e.batch

theorem batchRead (job : Decider.Build) (t : Decider.Target) (b : Bool) :
    Batch.Read (job.render (model t)) ((instances b).map frWord) (carried b) :=
  ⟨enc,rfl,decoded b⟩

theorem Outer.scalar (e : Outer t b d) (job : Decider.Build) :
    Batch.scalar (job.render (model t)) d (carried b) = (alphaWord b : Fr r) := by
  exact (congrArg (fun q : G₁z × G₁z => alphaOf (p := r) keccak256
    (frWord key.transcriptRepr) g1CodecC d.left.eval d.right.eval q.1 q.2)
    (collapsed b)).trans e.alpha

#assert_axioms carry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.decision [propext, Classical.choice, Quot.sound] native []
#assert_axioms batchRead [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.scalar [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
