import Midfall.Compiler.Production.Joint
import Midfall.Compiler.Decider.Preparation

/-! Two physically separate KZG parameter records. The accumulator check
uses leaf parameters. The decider proof check and the one batched
pairing use the larger setup. Relate them through exact setup equality
and preserve the one-challenge collision qualification. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance batchG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance batchG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.LoweringV2 Midfall.LoweringW
open YulSemantics.EVM
open Decider (Context Site Initialized Execution Run Accepts)
variable {leaf outer : DeciderRequest.Model} {out : CertOut} {cd : Bytes}
  {enc : Generator.AccumulatorEncoding} {p : PairingProduct}
  {job : Decider.Build} {C : Context}

/-- The same predicates as the separate reference checks except that
the KZG accumulator receives the parameters from its own leaf key. -/
def Separate (leaf outer : DeciderRequest.Model) (out : CertOut) (cd : Bytes) : Prop :=
  let R := renderOf outer out
  ∃ ms instW inst cfg a,
    decodeCalldata (p := r) R.plan.proofLayout R.cfg.numInstances R.E.g1 cd = some (ms,instW) ∧
    Midfall.LoweringV2.instOfWords? (p := r) instW = some inst ∧
    verifyMsgs (Gₜ := G₁z) R.E keccak256 Features.solidity (Decider.parameters outer) R.vk inst ms =
      .ok () ∧
    R.cfg.accumulator = some cfg ∧
    decodeAcc (p := r) (G₂ := G2fold) (Gₜ := G₁z) (Midfall.Lowering.toExec cfg)
      R.E.g1 accTable instW = some a ∧
    KzgAcc.check a (Decider.parameters leaf) accBases = true

theorem Shared.separate_iff (h : Shared leaf outer) :
    Separate leaf outer out cd ↔ RustAcceptsBoth (renderOf outer out) keccak256 cd := by
  unfold Separate
  rw [h.parameters]
  rfl

theorem Shared.complete (h : Shared leaf outer) (yes : Separate leaf outer out cd) :
    Decider.Raw outer out cd :=
  Decider.both_imply_batched (h.separate_iff.mp yes)

theorem Shared.sound (h : Shared leaf outer) (hc : outer.cfg.accumulator = some enc)
    (yes : Decider.Raw outer out cd) :
    Separate leaf outer out cd ∨ AlphaCollision (renderOf outer out) keccak256 cd :=
  (rust_or_collision_of_leanAcceptsAcc (renderOf outer out) keccak256 cd enc hc yes).imp_left
    h.separate_iff.mpr

theorem Shared.at_most_one (h : Shared leaf outer)
    {a : KzgAcc (Fr r) G₁z G2fold G₁z} {d : DualMSM (Fr r) G₁z G2fold G₁z}
    {ms : List (Msg (Fr r) G₁z)} {u : Array (Fr r)} {α β : Fr r}
    (hp : prepareMsgs (Gₜ := G₁z) outer.E keccak256 Features.solidity outer.vk u ms = .ok d)
    (bad : d.check (Decider.parameters outer) = false ∨
      a.check (Decider.parameters leaf) accBases = false)
    (hα : batchedCheck (Decider.parameters outer) α d a accBases = true)
    (hβ : batchedCheck (Decider.parameters outer) β d a accBases = true) : α = β := by
  rw [h.parameters] at bad
  unfold prepareMsgs at hp
  obtain ⟨⟨_,_⟩,hr,hp⟩ := Midfall.LoweringV3.AlgebraWidths.except_bind_ok hp
  obtain ⟨_,_,hp⟩ := Midfall.LoweringV3.AlgebraWidths.except_bind_ok hp
  cases hp
  exact batched_atMostOneRoot _ _ _ _ (Decider.Balance.prepared hr) bad _ _ hα hβ

theorem Shared.execution (h : Shared leaf outer) (hc : outer.cfg.accumulator = some enc)
    (e : Execution outer job p Backend.gas C) :
    (∀ cd, Separate leaf outer job.out cd → Accepts p Backend.gas job.files C cd) ∧
    (∀ cd, Accepts p Backend.gas job.files C cd →
      Separate leaf outer job.out cd ∨ AlphaCollision (renderOf outer job.out) keccak256 cd) :=
  ⟨fun _ hy => (e.decoded _).mpr (h.complete hy),
   fun _ hy => h.sound hc ((e.decoded _).mp hy)⟩

variable {W : ExecEnv} {addr : U256} {site : Site} {small : Bytes}
  {j : Delivery.Job} {b : Delivery.Receipt}
  {entry : Option Report} {origin : Origin} {name : String}

/-- Consumer to source semantics for the accumulator case. A single
report suffices after full leaf query recomputation. The two-check
statement is a conditional consequence of source acceptance. -/
theorem joint_start (ok : Delivery.Receipt.check j b = true)
    (hk : pairCheck small j.input b.pairing = true)
    (h : matchesReply origin name b.pairing entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : j.target.pin = Site.pin site) :
    ∃ l gi job C, Delivered p j b gi job ∧ Joint p small j.input l gi ∧ job.files = b.files ∧
      Initialized p Backend.gas b.files (Site.put site W) addr
        (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job p Backend.gas C ∧
      (∀ cd, Separate l.input gi job.out cd → Accepts p Backend.gas b.files C cd) ∧
      (∀ enc, gi.cfg.accumulator = some enc → ∀ cd, Accepts p Backend.gas b.files C cd →
        Separate l.input gi job.out cd ∨ AlphaCollision (renderOf gi job.out) keccak256 cd) := by
  obtain ⟨gi,job,C,he,e,hi,runs⟩ := delivery_start ok h law ho hr hw ha ready hp
  obtain ⟨l,hj,_⟩ := he.joint hk
  refine ⟨l,gi,job,C,he,hj,e,hi,runs,?_,?_⟩
  · rw [←e]
    exact fun _ yes => (runs.decoded _).mpr (hj.common.complete yes)
  · rw [←e]
    exact fun _ henc => (hj.common.execution henc runs).2

#assert_axioms Shared.separate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.at_most_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms joint_start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

