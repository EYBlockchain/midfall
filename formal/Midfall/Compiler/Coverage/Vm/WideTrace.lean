import Midfall.Compiler.Coverage.Vm.WideF2
import Midfall.Compiler.Coverage.Vm.WideFrozen
import Midfall.Compiler.Coverage.SyntaxTwoLeafPairChecks
import Midfall.Compiler.Coverage.SyntaxTwoLeafArrival
import Midfall.Compiler.Coverage.Vm.LastReject

/-! The entire emitted verifier reaches the same two-leaf pairing query as the recorded reference. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide.Trace

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
open Midfall.LoweringW
open Midfall.Yul.Bridge (Obs)
open Backend.F1 (Guard)
open Backend (product gas)
open WidenedWitness (Replay context)
open Solidity (top mainBlock fresh)
open Invocation.Arrival (Packet Path)
open TwoLeaf (input model instances proof calldata sample carried leftPoint rightPoint
  batchedLeft batchedRight alphaWord reference scaled Outer)
variable {b : Bool} {t : Decider.Target} {d : Guard} {job : Decider.Build}
  {fuel : Nat} {ver : Source.Verifier} {V : Parser.Concrete} {s u v : EvmState}
  {R : Render r G₁z G2fold G₁z} {iw : Array Word256}
  {acc : KzgAcc (Fr r) G₁z G2fold G₁z} {ms : List (Msg (Fr r) G₁z)}

abbrev Route (t : Decider.Target) (job : Decider.Build) (b : Bool)
    (ver : Source.Verifier) (d : Guard) (V : Parser.Concrete) (s u v : EvmState) :=
  Path (model t) job (context t job) (calldata b) ver ((instances b).map frWord) d V s u v

def response (t : Decider.Target) (job : Decider.Build) (b : Bool) (v : EvmState) :=
  Solidity.finish (Final.observed (fresh (context t job).world (calldata b))
    (Final.layout job.out.out.plan) v b)

theorem value (t : Decider.Target) (job : Decider.Build) :
    (context t job).world.callvalue = 0 := by
  unfold context Decider.Site.context Decider.Site.put
  split <;> rfl

theorem path (e : Outer t b d)
    (h : Decider.Built fuel (model t) t job ver)
    (r : Replay fuel (model t) t job (sample true) (sample false)) :
    ∃ V s u v, Route t job b ver d V s u v ∧
      ∀ o, Decider.Run product gas job.files (context t job) (calldata b) o ↔
        o = response t job b v := by
  obtain ⟨_,p⟩ := e.packet h r
  obtain ⟨V,s,u,v,hp⟩ := p.path h r.backend r.installed
  refine ⟨V,s,u,v,hp,?_⟩
  intro o
  have hr := hp.verdict p h r.backend r.installed (value t job) o
  dsimp only at hr
  rw [e.decision] at hr
  exact hr

theorem evaluated {a : Fr r} {x y : G₁z}
    (hs : Batch.scalar R d acc = a) (hc : acc.fullyCollapse #[] = (x,y)) :
    batchedInputs R keccak256 d acc =
      (d.left.eval * gsmul a x,d.right.eval * gsmul a y) := by
  change (d.left.eval * gsmul (Batch.scalar R d acc) (acc.fullyCollapse #[]).1,
    d.right.eval * gsmul (Batch.scalar R d acc) (acc.fullyCollapse #[]).2) = _
  rw [hs,hc]

theorem mixed_frame {f : YulSemantics.FunEnv (Bridge.Dialect (callsOf product) gas)}
    (p : LastCall R iw d f V s u v) (read : Batch.Read R iw acc)
    (he : R.E.g1 = g1CodecC) (hg : R.encG2 = g2foldToEip)
    (hb : R.params.nG2Prepared = (g2foldExp 1)⁻¹) (hn : R.params.sG2Prepared = scaled) :
    let z := batchedInputs R keccak256 d acc
    Final.input (Final.layout R.plan) v = TwoLeaf.query z.1 z.2 := by
  let z := batchedInputs R keccak256 d acc
  have hq : Final.input (Final.layout R.plan) v =
      pairingFrame [(R.E.g1.toEip z.2,R.encG2 R.params.nG2Prepared⁻¹),
        (R.E.g1.toEip z.1,R.encG2 R.params.sG2Prepared⁻¹)] := p.mixed read
  rw [he,hg,hb,hn,inv_inv] at hq
  exact hq

theorem request (e : Outer t b d) (p : Route t job b ver d V s u v) :
    Final.input (Final.layout job.out.out.plan) v = (reference b).batched := by
  have hm := mixed_frame p.final (TwoLeaf.batchRead job t b) rfl rfl rfl rfl
  dsimp only at hm
  have hb := evaluated (e.scalar job) (TwoLeaf.collapsed b)
  rw [hb] at hm
  exact hm.trans e.batched

#assert_axioms value [propext, Classical.choice, Quot.sound] native []
#assert_axioms path [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluated [propext, Classical.choice, Quot.sound] native []
#assert_axioms mixed_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms request [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide.Trace
