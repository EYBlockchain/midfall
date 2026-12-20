import Midfall.Compiler.DeciderRequest.Correct
import Midfall.Compiler.Decider.Start

/-! Installation and cross-target equivalence for attested decider requests. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Decider (Build Target Files)
variable {q : Input} {bs : Bytes} {t : Target} {fuel maxK : Nat}
  {job : Build} {f : Option Bytes} {files : Files}

variable {gi gj : Model} {u : Target}

open YulSemantics.EVM
open Decider (Initialized Execution Site Context Run Accepts)
open Solidity (fresh Yes No)

variable {W W' : ExecEnv} {addr addr' : U256} {site : Site}
  {C C' : Context} {args args' : Bytes} {budget : Nat} {other : Build}

/-- Any successful source deployment, including accepted argument suffixes. -/
theorem Certified.after (h : Certified fuel bs t gi job)
    (hi : Initialized Backend.product Backend.gas job.files W addr args C) :
    Execution gi job Backend.product Backend.gas C :=
  Decider.after h.generated h.denotes.laws (Decider.can_sample _ _) hi

theorem Certified.start (h : Certified fuel bs t gi job)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : t.pin = Site.pin site) :
    ∃ C, Initialized Backend.product Backend.gas job.files (Site.put site W) addr
      (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job Backend.product Backend.gas C :=
  Decider.start h.generated h.denotes.laws (Decider.can_sample _ _) hw ha ready hp

theorem Certified.start_inline (h : Certified fuel bs t gi job)
    (hp : t.pin = none) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ C, Initialized Backend.product Backend.gas job.files W addr
      (Decider.Deploy.encode addr none) C ∧ Execution gi job Backend.product Backend.gas C :=
  Decider.start_inline h.generated hp h.denotes.laws hw ha

/-- The files provided to the checker are the ones that get deployed.
Both original bytes and target are bound by the same certificate. -/
theorem install (hc : check fuel bs t files = true) (hs : Attested bs)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : t.pin = Site.pin site) :
    ∃! gi, Denotes bs t gi ∧ ∃ job C, Certified fuel bs t gi job ∧ job.files = files ∧
      Initialized Backend.product Backend.gas files (Site.put site W) addr
        (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job Backend.product Backend.gas C := by
  obtain ⟨gi,⟨hd,_,job,h,rfl⟩,_⟩ := checked hc hs
  obtain ⟨C,hi,he⟩ := h.start hw ha ready hp
  exact ⟨gi,⟨hd,job,C,h,rfl,hi,he⟩,fun _ hx => hx.1.unique hd⟩

/-- The instance layout, encoded calldata, and accepted raw byte strings
do not depend on the target chosen for the same input file. -/
theorem Certified.same (h : Certified fuel bs t gi job) (k : Certified budget bs u gj other) :
    job.out.out.plan.proofLayout = other.out.out.plan.proofLayout ∧
    (∀ π x, job.encode gi π x = other.encode gj π x) ∧
    (∀ cd, Decider.Raw gi job.out cd ↔ Decider.Raw gj other.out cd) := by
  obtain ⟨_,hv⟩ := h.built
  obtain ⟨_,kv⟩ := k.built
  exact Decider.common hv kv (h.denotes.same k.denotes)

/-- Both constructors must have completed, possibly in different worlds.
This establishes the same native decision for both resulting contexts. -/
theorem Certified.agreement (h : Certified fuel bs t gi job) (k : Certified budget bs u gj other)
    (hi : Initialized Backend.product Backend.gas job.files W addr args C)
    (hi' : Initialized Backend.product Backend.gas other.files W' addr' args' C') :
    (∀ π x, job.encode gi π x = other.encode gj π x) ∧
    (∀ cd, Accepts Backend.product Backend.gas job.files C cd ↔
      Accepts Backend.product Backend.gas other.files C' cd) ∧
    (∀ cd, Runtime.Method cd → ∀ x y,
      Run Backend.product Backend.gas job.files C cd x →
      Run Backend.product Backend.gas other.files C' cd y →
      (Yes (fresh C.world cd) x ↔ Yes (fresh C'.world cd) y) ∧
      (No (fresh C.world cd) x ↔ No (fresh C'.world cd) y)) := by
  obtain ⟨_,hv⟩ := h.built
  obtain ⟨_,kv⟩ := k.built
  have x := hv.initialized h.denotes.laws hi
  have y := kv.initialized k.denotes.laws hi'
  exact Decider.agreement h.generated k.generated (h.denotes.same k.denotes)
    h.denotes.laws (Decider.can_sample _ _) x.1 x.2.1
    k.denotes.laws (Decider.can_sample _ _) y.1 y.2.1

#assert_axioms Certified.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.start_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms install [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.agreement [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

