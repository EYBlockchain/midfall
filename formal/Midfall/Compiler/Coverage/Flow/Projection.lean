import Midfall.Compiler.Coverage.Flow.Shape
import Midfall.Compiler.Coverage.Flow.Scratch

/-! Recover the semantic transcript and its memory safety directly from a planned layout. -/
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

open NativeSchedule (permCount evalCount)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open PlanNew (pn)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n a k : Nat} {cs : Array Nat} {l : Vm.Plan} {z : Site}

variable {cfg : VerifierMemoryLayoutConfig} {pv : PlanView}

structure Origin (z : Site) (l : Vm.Plan) (cfg : VerifierMemoryLayoutConfig) : Prop where
  metadata : l.meta_ = z.s.metadata.setNumPointSets z.k
  offsets : l.proofLayout = z.offsets
  memory : l.memory = Spill.adjust (Layout.allocated z.s z.n z.k l.vk z.v cfg)
  bytes : z.bytes = l.vk.len

theorem Scratch.moved {s : Streams} {m : VerifierMemoryLayout} {n a w : Nat}
    (p : Scratch s m n a w) : Scratch s (Spill.adjust m) n a w :=
  ⟨p.selector,p.batch,p.denoms,p.qreturn,p.temp,p.stack,p.pcsSource,p.pcsTrace,p.pcsFinal⟩

namespace Origin
variable (h : Origin z l cfg)
include h

theorem addresses : Addresses z.s l.memory z.v z.t z.a := by
  rw [h.memory]
  unfold Site.a Site.evals Site.t
  rw [h.bytes]
  exact (Flow.addresses _ _ _ _ _ _).moved

theorem scratch : Scratch z.s l.memory z.n z.a cfg.quotientStateWords := by
  rw [h.memory]
  unfold Site.a Site.evals Site.t
  rw [h.bytes]
  exact (Flow.scratch z.s z.n z.k l.vk z.v cfg).moved

theorem spill : l.memory.pcs = cfg.pcs := by
  rw [h.memory]; rfl

theorem slots (sh : Shape vk z) : Parser.slots vk l = z.all := by
  have m := h.addresses
  simp only [Parser.slots,traceSlots,algebraSlots,tailSlots,sh.adv,sh.lookups,sh.groups,sh.perm,
    sh.trash,sh.quotient,sh.evals,m.adviceComms,m.theta,m.lookupMComms,m.beta,m.gamma,m.permZComms,
    m.lookupHelperComms,m.lookupZComms,m.trashChallenge,m.trashcanComms,m.y,m.quotientLimbComms,
    m.x,m.reversedEvals,m.x1,m.x2,m.fCom,m.x3,m.qEvalCptr,m.x4,m.pi,pn_offset,h.offsets,z.q_eq]
  rfl

theorem expected (sh : Shape vk z) (hm : pv.memory = l.memory)
    (hl : pv.proofLayout = l.proofLayout) (hn : pv.numInstances = z.n) :
    Parser.expected vk l pv = z.events := by
  simp only [Parser.expected,publicPositions,hm,hl,hn,h.slots sh,h.addresses.transcript,
    h.addresses.vk,pn_offset,h.offsets,z.stop_eq]
  rfl

theorem fits (sh : Shape vk z) (hm : pv.memory = l.memory)
    (hl : pv.proofLayout = l.proofLayout) (hn : pv.numInstances = z.n)
    (hr : z.n < r) : Parser.Fits vk l pv := by
  rw [Parser.Fits,h.expected sh hm hl hn,h.slots sh,hm,hn,h.offsets,h.metadata,
    sh.adv,h.addresses.transcript,h.addresses.vk,pn_offset,← h.bytes]
  exact ⟨rfl,hr,z.spared,z.safe⟩

end Origin

#assert_axioms Origin.fits [propext, Classical.choice, Quot.sound] native []

theorem Site.eval_eq (z : Site) : z.offsets.evalCptr = z.afterCom := by
  simp only [offsets,WirePlan.offsets,ProofSection.new,ProofSection.end,
    show Generator.g1Bytes = 128 by rfl,WirePlan.look,Streams.lookupCommitments,
    afterCom,z.s.length_commitments]
  omega

theorem Site.f_eq (z : Site) : z.offsets.wCptr = z.afterEval := by
  change z.offsets.evalCptr + z.s.evals.length * 32 = _
  rw [z.eval_eq,Nat.mul_comm z.s.evals.length]
  rfl

theorem Site.pi_eq (z : Site) : z.offsets.pi.start = z.q + z.k * 32 := by
  change z.offsets.qEvalCptr + z.k * 32 = _
  rw [z.q_eq]

theorem Site.pointCheck (fit : z.Fits) (pc : z.pc = abiVerifyProofProofCptr)
    (hl : pv.proofLayout = z.offsets) (hv : pv.memory.vkMptr = Layout.atOffset z.v)
    (hlen : 160 ≤ pv.vk.len) : PointCheck.check pv = true := by
  rw [PointCheck.check_iff,PointCheck.Shape]
  have hs : PointCheck.stop pv = z.afterCom := by
    rw [PointCheck.stop,PointCheck.plan,PointCheck.start,hl,z.prefix_eq,
      Nat.mul_comm z.s.commitments.length]
    rfl
  have hf : PointCheck.fPos pv = z.afterEval := by
    rw [PointCheck.fPos,hs,PointCheck.plan,hl,Nat.mul_comm]
    rfl
  have hp : PointCheck.piPos pv = z.q + z.k * 32 := by
    rw [PointCheck.piPos,hf,PointCheck.plan,hl]
    rfl
  have ht : PointCheck.limit pv = z.stop := by
    rw [PointCheck.limit,hp,Nat.mul_comm z.k]
    rfl
  have hm : PointCheck.scratch pv = z.v := by rw [PointCheck.scratch,hv]; exact pn_offset _
  have h1 := fit.memory
  have h2 := fit.abi
  have h3 := z.start_bound
  have h4 := z.evals_le
  have h5 := z.v_le
  unfold edge cap at h1
  unfold cap at h2
  unfold buf at h3
  rw [hs,hf,hp,ht,hm,PointCheck.start,hl,z.eval_eq,z.f_eq,z.pi_eq,z.stop_eq]
  exact ⟨pc,rfl,rfl,z.f_eq.symm,rfl,rfl,by omega,by omega,by omega,hlen⟩

#assert_axioms Scratch.moved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Origin.spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Origin.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Origin.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.pointCheck [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
