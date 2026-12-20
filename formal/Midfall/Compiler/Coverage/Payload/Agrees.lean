import Midfall.Compiler.Coverage.Payload.Ground

/-! Derive every payload word and environment check from key shape and native circuit facts. -/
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


theorem header_map (xs : List G₁z) :
    (xs.map encodeG1).map LoweringV3.g1WordsBytes = xs.map g1CodecC.toEip := by
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => point x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem agrees (hg : Ground gi)
    (h : Vk.Shape (buildInputsOf gi m) (renderOf gi o).pv.vk)
    (he : o.out.plan.meta_.rotationLast = m.rotationLast) :
    LoweringV3.PayloadAgrees (P := pairingC) (renderOf gi o) := by
  obtain ⟨hp,hq⟩ := g2s h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,acc_shape h hg.geometry,?_,?_,?_,?_,?_,
    le_trans (by decide : 11 ≤ 31) (get_length h)⟩
  · refine (header_word (i := 0) h (by decide)).trans ?_; rfl
  · refine (header_word (i := 1) h (by decide)).trans ?_; rfl
  · refine (header_word (i := 2) h (by decide)).trans ?_; rfl
  · refine (header_word (i := 3) h (by decide)).trans ?_; rfl
  · refine (header_word (i := 4) h (by decide)).trans ?_; rfl
  · refine (header_word (i := 5) h (by decide)).trans ?_; rfl
  · refine (header_word (i := 6) h (by decide)).trans ?_
    change frWord (powVartime gi.vk.domain.omegaInv m.rotationLast.natAbs) =
      frWord (gi.vk.domain.omegaInv ^ o.out.plan.meta_.rotationLast.natAbs)
    rw [LoweringV3.LagrangeAlg.powVartime_eq_pow,he]
  · refine (g1_header h).trans ?_
    change _ = gi.E.g1.toEip pairingC.g₁
    rw [hg.env]; rfl
  · refine (hp).trans ?_
    change g2foldToEip gi.srs.g2 = gi.encG2 pairingC.g₂
    rw [hg.encode,hg.generator]; rfl
  · refine (hq).trans ?_
    change g2foldToEip gi.srs.sG2⁻¹ = gi.encG2 gi.srs.sG2⁻¹
    rw [hg.encode]
  · erw [h.fixed,header_map]
    change _ = gi.vk.fixedCommitments.toList.map gi.E.g1.toEip
    rw [hg.env]; rfl
  · erw [h.perm,header_map]
    change _ = gi.vk.permutation.commitments.toList.map gi.E.g1.toEip
    rw [hg.env]; rfl

theorem environment (hg : Ground gi) (hi : Initial gi.vk gi.cfg.numInstances b₀ cs)
    (h : Vk.Shape (buildInputsOf gi m) (renderOf gi o).pv.vk)
    (hk : o.out.model.k = gi.vk.domain.k) (hb : o.out.model.numNegLagranges = b₀ + 1) :
    EnvAgrees (P := pairingC) gi.E gi.vk (renderOf gi o).pv
      (renderOf gi o).params (renderOf gi o).sG2gen := by
  have hd := hi.key.domain
  refine ⟨rfl,?_,⟨hd.size,hk.symm⟩,hd.bary,hd.inverse,?_,?_,?_,rfl,?_⟩
  · rw [hg.env]; rfl
  · rw [hd.size]; exact hd.order
  · erw [(blindCount_iff ..).mp hi.dimensions.blind.1]
    exact hb
  · change gi.srs.g2⁻¹ = pairingC.g₂⁻¹
    rw [hg.generator]; rfl
  · change LoweringV3.payloadWord (renderOf gi o).pv 0 = _
    rw [header_word h (by decide)]; rfl

end Payload


#assert_axioms Payload.header_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.agrees [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.environment [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
