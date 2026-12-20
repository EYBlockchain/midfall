import Midfall.Compiler.Coverage.Payload.Storage
import Midfall.Compiler.Coverage.SyntaxPackage
import Midfall.Compiler.Coverage.Pcs.NativeWidth

/-! Close the widened layout, environment, payload, ABI, constant table and slot gate from native data and the lowered plan. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}

variable {key : Vk.Inputs} {pv : PlanView} {m : ConstraintSystemMeta}
  {gi : DeciderRequest.Model} {o : CertOut}

variable {x : Release.Pinned.Request} {q : DeciderRequest.Input} {t : Decider.Target}
  {c : Codegen.Target} {b₀ : Nat} {cs : Array Nat}

variable {cfg : VerifierMemoryLayoutConfig} {s₀ : Streams} {l : Vm.Plan}

variable {ar : Solidity.Artifact}
open Pcs (references needed)


structure Realized (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat)
    (cfg : VerifierMemoryLayoutConfig) (o : CertOut) : Prop where
  layout : Shaped gi b cs (needed (schedule gi.vk b cs)) cfg o
  reserve : Reserve cfg
  key : Vk.Shape (buildInputsOf gi (schedule gi.vk b cs).metadata) o.out.plan.vk
  short : o.out.plan.vk.len < 2^96

structure Sites (v : Key) (b : Nat) (cs : Array Nat) : Prop where
  distinct : Pcs.Scan.Distinct ((references v b cs).map Prod.snd) (Pcs.point v)
  multi : ¬((references v b cs).map Prod.fst).Nodup

theorem accepts (h : BaseAdvertised c x) : Decider.Accepted x.input :=
  ⟨h.circuit.shape,⟨.inl rfl,rfl,rfl,literal⟩,.inl ⟨rfl,rfl⟩,.inl rfl⟩

theorem Realized.published (hr : Realized gi b₀ cs cfg ar.output)
    (hi : Initial gi.vk gi.cfg.numInstances b₀ cs) (ha : Decider.Accepted gi)
    (hl : Decider.Lowered gi ar) : Syntax.Published gi ar :=
  Syntax.generated hl ha hr.layout
    (Syntax.small hi ((Pcs.needed_bound _).trans hi.fits.traces) hr.short) hr.reserve.syntax_ok

theorem Realized.native (hr : Realized gi b₀ cs cfg o)
    (hi : Initial gi.vk gi.cfg.numInstances b₀ cs) (hs : Sites gi.vk b₀ cs) :
    NativeSchedule.check gi.vk o.out.plan.proofLayout = true := by
  rw [proof_shape hr.layout]
  exact Pcs.native_check hi hs.distinct hs.multi _

theorem Realized.common (hr : Realized gi b₀ cs cfg ar.output) (hg : Ground gi)
    (hi : Initial gi.vk gi.cfg.numInstances b₀ cs) (hn : Space gi.cfg.numInstances)
    (hl : Decider.Lowered gi ar) : Common gi ar.output :=
  Payload.common hg hi hn ((Pcs.needed_bound _).trans hi.fits.traces) hr.layout
    hr.reserve.limited (Flow.built hl) hr.key

theorem Realized.fits (hr : Realized gi b₀ cs cfg ar.output)
    (hg : Ground gi) (ha : Decider.Accepted gi) (hi : Initial gi.vk gi.cfg.numInstances b₀ cs)
    (hn : Space gi.cfg.numInstances) (hs : Sites gi.vk b₀ cs)
    (hl : Decider.Lowered gi ar) : Decider.fits (P := pairingC) gi ar = true := by
  have hc := hr.common hg hi hn hl
  have hp := hr.published hi ha hl
  have he := (Syntax.assembly (Flow.built hl)).embedded
  rw [hg.separate] at he
  simp only [Decider.fits,Bool.and_eq_true,decide_eq_true_eq ]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨(environmentCheck_iff _).mpr hc.env,(payloadCheck_iff _).mpr hc.key⟩,hc.layout⟩,(wireCheck_iff _).mpr hc.wire⟩,hc.size⟩,hp.consistent (hr.native hi hs)⟩,
    slots hr.layout⟩,lt_trans hr.short (by decide)⟩,hp.fixed⟩,by rw [he]; rfl⟩

end Payload


#assert_axioms Payload.accepts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.Realized.published [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.Realized.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.Realized.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.Realized.fits [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
