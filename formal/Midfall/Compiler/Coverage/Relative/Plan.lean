import Midfall.Compiler.Coverage.Relative.Generate

/-! Lift the checked arithmetic artifact to a bound verifier bundle on the base and widened interfaces. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

open Midfall.Generator.QuotientBlocks Qvm.Emit Qvm.Emit.Check
variable {b u : Nat} {cs : Array Nat} {w : Arithmetic.Candidate}
  {parts : QuotientIdentityParts} {pcs : PcsMemoryRequirements}
  {z : PlannedQuotient} {l : Vm.Plan} {o : CertOut}


open Payload (Common Space Ground Sites Realized)
open Qvm.Emit.Check
open Pcs (needed)

namespace Relative


abbrev Frame (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat)
    (cfg : VerifierMemoryLayoutConfig) (o : CertOut) :=
  Flow.PcsProof.Frame gi.vk gi.cfg.numInstances b cs (needed (schedule gi.vk b cs)) cfg o.out.plan

theorem frame (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Sites gi.vk b cs)
    (hm : Materialized gi b cs o) :
    ∃ cfg, Realized gi b cs cfg o ∧ Frame gi b cs cfg o := by
  obtain ⟨w,parts,u,pcs,z,jobs,hw,_,_,he,_,_⟩ := hm
  have hr := realized (o := o) hi hw he
  exact ⟨_,hr,he.assembly (i := basis gi b cs) hi hw (hr.native hi hs)⟩

structure Routed (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat)
    (B : Solidity.Bundle) : Prop where
  payload : Materialized gi b cs B.base.output
  mode : B.base = .qvm B.base.output
  planned : Decider.plan (P := pairingC) gi .qvm true = some B

theorem plan (hg : Ground gi) (ha : Decider.Accepted gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Space gi.cfg.numInstances)
    (hs : Sites gi.vk b cs) (he : Arithmetic.generate (P := pairingC) gi = .ok o)
    (hm : Materialized gi b cs o) :
    ∃ B, Routed gi b cs B ∧ B.base = .qvm o := by
  have hl : Decider.lower (P := pairingC) gi .qvm true = some (.qvm o) := by
    change (Arithmetic.generate (P := pairingC) gi).toOption.map Solidity.Artifact.qvm = _
    rw [he]; rfl
  obtain ⟨cfg,hr,hf⟩ := frame hi hs hm
  obtain ⟨B,hb,hbase⟩ := hf.toAssembler.assemble (ar := .qvm o)
  have hp := hr.fits hg ha hi hn hs (Decider.lowered hl).2
  refine ⟨B,⟨?_,?_,?_⟩,hbase⟩
  · rw [hbase]; exact hm
  · rw [hbase]; rfl
  · exact Option.bind_eq_some_iff.mpr ⟨_,hl,Option.bind_eq_some_iff.mpr
      ⟨_,hb,by rw [hp]; rfl⟩⟩

theorem plan_base (h : BaseAdvertised c x) (hi : Initial x.key x.instances b cs)
    (hn : Space x.instances) (hs : Sites x.key b cs) :
    ∃ B, Routed x.input b cs B ∧
      Arithmetic.checked (P := pairingC) x.input = some B.base.output := by
  obtain ⟨o,he,hm⟩ := generated h hi
  obtain ⟨B,hb,hx⟩ := plan (Payload.pinned x) (Payload.accepts h) hi hn hs he hm
  obtain ⟨_,hr,_⟩ := frame (gi := x.input) hi hs hm
  have hp := hr.common (Payload.pinned x) hi hn
    (show Decider.Lowered x.input (.qvm o) from .qvm (.relative (Arithmetic.generated he)))
  exact ⟨B,hb,by rw [hx]; exact hm.checked hi rfl (hp.check h) he⟩

theorem plan_wide (h : Advertised t q) (hd : q.Denotes t gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hn : Space gi.cfg.numInstances)
    (hs : Sites gi.vk b cs) : ∃ B, Routed gi b cs B := by
  obtain ⟨o,he,hm⟩ := generated_wide h hd hi
  obtain ⟨B,hb,_⟩ := plan (Payload.widened h hd) (Decider.accepted_ok (h.accepted hd).1)
    hi hn hs he hm
  exact ⟨B,hb⟩

end Relative


#assert_axioms Relative.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.plan_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.plan_wide [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
