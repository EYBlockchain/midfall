import Midfall.Compiler.Coverage.Receipt

/-! Generate a provisional evaluator, then verify that changing its
deployment pin cannot change the evaluator source. Only the verifier's
expected length and hash are pin dependent. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.LoweringV2
open Midfall.Generator.QuotientBlocks Midfall.Generator.QuotientFold
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew

local instance previewG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance previewG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


namespace Preview

open Decider (Build Target)
open DeciderRequest (Input Model)
open DeciderRequest.Bootstrap (provisional preview target finalize)

private theorem pair {A B C : Type} {u : Except Fault A}
    {f : A → Except Fault B} {g : A → Except Fault C} {y : B} {z : C}
    (h : (u >>= f) = .ok y) (k : (u >>= g) = .ok z) :
    ∃ a, f a = .ok y ∧ g a = .ok z := by
  obtain ⟨a,ha,hy⟩ := Runs.bind.mp h
  obtain ⟨b,hb,hz⟩ := Runs.bind.mp k
  cases Except.ok.inj (ha.symm.trans hb)
  exact ⟨a,hy,hz⟩

abbrev Verifier := Halo2Verifier VerifierMemoryLayout ProofCalldataLayout

def flags (f : RenderFlags) (p : Evaluator.Pin) : RenderFlags :=
  { f with externalQuotient := true, expectedQuotient := some p }

def clear (v : Verifier) : Verifier :=
  { v with expectedQuotientCodehash := none, expectedQuotientLen := none }

variable {p q : Evaluator.Pin}

theorem model {f : RenderFlags} {l : Vm.Plan} {blocks : Vm.Plan → Bool → QuotientComputationBlocks}
    {i : ArtifactBuildInputs} {x y : Verifier}
    (hx : generateVerifierFromPlan blocks i (flags f p) l = .ok x)
    (hy : generateVerifierFromPlan blocks i (flags f q) l = .ok y) :
    clear x = clear y := by
  unfold generateVerifierFromPlan flags at hx hy
  dsimp only at hx hy
  obtain ⟨digest,hx,hy⟩ := pair hx hy
  obtain ⟨rendering,hx,hy⟩ := pair hx hy
  obtain ⟨pcs,hx,hy⟩ := pair hx hy
  obtain ⟨phases,hx,hy⟩ := pair hx hy
  obtain ⟨acc,hx,hy⟩ := pair hx hy
  obtain ⟨smoke,hx,hy⟩ := pair hx hy
  obtain ⟨rhs,hx,hy⟩ := pair hx hy
  cases hx
  cases hy
  rfl

def reset (o : GenOut) : GenOut := {o with model := clear o.model}

theorem generated {f : RenderFlags} {δ : Fr r} {key : Key} {cfg : GeneratorConfig}
    {vk : Halo2VerifyingKey} {i : ArtifactBuildInputs} {x y : GenOut}
    (hx : generateAll Features.solidity δ key cfg vk i (flags f p) = .ok x)
    (hy : generateAll Features.solidity δ key cfg vk i (flags f q) = .ok y) :
    reset x = reset y := by
  unfold generateAll at hx hy
  obtain ⟨m,hx,hy⟩ := pair hx hy
  obtain ⟨l,hx,hy⟩ := pair hx hy
  obtain ⟨b,hx,hy⟩ := pair hx hy
  obtain ⟨v,hv,hx⟩ := Runs.bind.mp hx
  obtain ⟨w,hw,hy⟩ := Runs.bind.mp hy
  have hm := model hv hw
  split at hx
  · cases hx
    split at hy
    · cases hy
      exact congrArg (GenOut.mk l b) hm
    · cases hy
  · cases hx

def setPin (gi : DeciderRequest.Model) (p : Evaluator.Pin) : DeciderRequest.Model :=
  {gi with flags := flags gi.flags p}

variable {gi gj : DeciderRequest.Model} {x y : CertOut} {rqt : DeciderRequest.Input}

theorem unpinned (hx : Generates (setPin gi p) x) (hy : Generates (setPin gi q) y) :
    Decider.unpinned x = Decider.unpinned y := by
  unfold Generates Generator.Certified.generate at hx hy
  obtain ⟨m,hx,hy⟩ := pair hx hy
  obtain ⟨payload,hx,hy⟩ := pair hx hy
  obtain ⟨fp,hx,hy⟩ := pair hx hy
  obtain ⟨u,hu,hx⟩ := Runs.bind.mp hx
  obtain ⟨v,hv,hy⟩ := Runs.bind.mp hy
  cases hx
  cases hy
  exact congrArg (CertOut.mk fp) (generated (p := p) (q := q) (f := gi.flags) hu hv)

set_option maxHeartbeats 1050000 in
theorem arithmetic_unpinned
    (hx : Arithmetic.generate (setPin gi p) = .ok x)
    (hy : Arithmetic.generate (setPin gi q) = .ok y) :
    Decider.unpinned x = Decider.unpinned y := by
  unfold Arithmetic.generate Arithmetic.buildVM at hx hy
  obtain ⟨m,hx,hy⟩ := pair hx hy
  obtain ⟨base,hx,hy⟩ := pair hx hy
  obtain ⟨rel,hx,hy⟩ := pair hx hy
  obtain ⟨fp,hx,hy⟩ := pair hx hy
  obtain ⟨l,hx,hy⟩ := pair hx hy
  obtain ⟨b,hx,hy⟩ := pair hx hy
  obtain ⟨v,hv,hx⟩ := Runs.bind.mp hx
  obtain ⟨w,hw,hy⟩ := Runs.bind.mp hy
  have hm := model hv hw
  split at hx
  · cases hx
    split at hy
    · cases hy
      exact congrArg (CertOut.mk fp) (congrArg (GenOut.mk l b) hm)
    · cases hy
  · cases hx

def method (gi : DeciderRequest.Model) :=
  if (Decider.probe gi).isNone then Arithmetic.generate gi else Generator.Certified.generate gi

theorem same_method (hx : method (setPin gi p) = .ok x) (hy : method (setPin gi q) = .ok y) :
    Decider.unpinned x = Decider.unpinned y := by
  have he : Decider.probe (setPin gi p) = Decider.probe (setPin gi q) := rfl
  unfold method at hx hy
  rw [he] at hx
  split at hx
  · rename_i hp
    rw [ite_eq_left hp] at hy
    exact arithmetic_unpinned hx hy
  · rename_i hp
    rw [ite_eq_right hp] at hy
    exact unpinned hx hy

theorem same_input (h : rqt.Denotes (.external p) gi) (k : rqt.Denotes (.external q) gj) :
    gi = setPin gi p ∧ gj = setPin gi q := by
  unfold DeciderRequest.Input.Denotes at h k
  cases e : rqt.setup with
  | none =>
    rw [e] at h k
    subst gi gj
    exact ⟨rfl,rfl⟩
  | some a =>
    rcases a with ⟨xs,pt⟩
    rw [e] at h k
    obtain ⟨s,hs,rfl⟩ := h
    obtain ⟨u,hu,rfl⟩ := k
    rw [Ceremony.Input.unique hs hu]
    exact ⟨rfl,rfl⟩

variable {fuel budget : Nat} {first final : Decider.Build}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
theorem vm (h : Decider.generate fuel gi (.external p) = some first) :
    method gi = .ok first.out ∧ ∃ src, first.files.evaluator = some src ∧
      Evaluator.render (Decider.unpinned first.out) = some src := by
  obtain ⟨v,hv⟩ := Decider.built h
  constructor
  · have hpath := Decider.pinned_path h
    unfold Decider.attempt at hpath
    split at hpath
    · obtain ⟨b,hb,hr⟩ := Option.bind_eq_some_iff.mp hpath
      obtain ⟨z,_,hr⟩ := Option.bind_eq_some_iff.mp hr
      dsimp only at hr
      split at hr
      · cases hr
        obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain ⟨b',has,hb⟩ := Option.bind_eq_some_iff.mp hb
        split at hb
        · cases hb
          change (method gi).toOption.map Solidity.Artifact.qvm = some a at ha
          obtain ⟨o,hg,rfl⟩ := Option.map_eq_some_iff.mp ha
          change method gi = .ok b.base.output
          rw [(Decider.assembled has).1]
          exact Opening.option_ok hg
        · cases hb
      · cases hr
    · cases hpath
  · have callee := hv.callee
    cases he : first.files.evaluator with
    | none => rw [he] at callee; contradiction
    | some src =>
      rw [he] at callee
      obtain ⟨_,_,early,_⟩ := callee
      exact ⟨src,rfl,early⟩

theorem evaluator (h : rqt.Denotes (.external p) gi) (k : rqt.Denotes (.external q) gj)
    (hx : Decider.generate fuel gi (.external p) = some first)
    (hy : Decider.generate budget gj (.external q) = some final) :
    ∃ src, first.files.evaluator = some src ∧ final.files.evaluator = some src := by
  obtain ⟨gx,a,ha,ea⟩ := vm hx
  obtain ⟨gy,b,hb,eb⟩ := vm hy
  obtain ⟨ig,jg⟩ := same_input h k
  rw [ig] at gx
  rw [jg] at gy
  rw [same_method gx gy] at ea
  cases Option.some.inj (ea.symm.trans eb)
  exact ⟨a,ha,hb⟩

variable {maxK : Nat} {runtime : Bytes}

theorem source (hs : Advertised (.external p) rqt)
    (hi : rqt.Denotes provisional gi) (hj : rqt.Denotes (.external p) gj)
    (hx : Decider.generate fuel gi provisional = some first)
    (hy : Decider.generate budget gj (.external p) = some final)
    (hk : rqt.key.domain.k ≤ maxK) :
    ∃ src, final.files.evaluator = some src ∧
      preview maxK fuel (DeciderRequest.encode rqt) = some (rqt.frame,src) := by
  obtain ⟨src,a,b⟩ := evaluator hi hj hx hy
  refine ⟨src,b,DeciderRequest.Bootstrap.preview_iff.mpr ⟨first,?_,a⟩⟩
  refine DeciderRequest.bounded_iff.mpr ⟨rqt,rfl,hk,?_⟩
  rw [DeciderRequest.Input.generate_eq hi hs.positive,hx]
  rfl

theorem bootstrap (hs : Advertised (target runtime) rqt)
    (hi : rqt.Denotes provisional gi) (hj : rqt.Denotes (target runtime) gj)
    (hx : Decider.generate fuel gi provisional = some first)
    (hy : Decider.generate fuel gj (target runtime) = some final)
    (hk : rqt.key.domain.k ≤ maxK) :
    DeciderRequest.Bootstrap.generate maxK fuel (DeciderRequest.encode rqt) runtime =
      some (rqt.frame,final) := by
  obtain ⟨src,he,hp⟩ := source hs hi hj hx hy hk
  refine DeciderRequest.Bootstrap.generate_iff.mpr
    ⟨src,hp,DeciderRequest.Bootstrap.finalize_iff.mpr ⟨?_,he⟩⟩
  refine DeciderRequest.bounded_iff.mpr ⟨rqt,rfl,hk,?_⟩
  rw [DeciderRequest.Input.generate_eq hj hs.positive,hy]
  rfl

#assert_axioms model [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms unpinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms arithmetic_unpinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluator [propext, Classical.choice, Quot.sound] native []
#assert_axioms source [propext, Classical.choice, Quot.sound] native []
#assert_axioms bootstrap [propext, Classical.choice, Quot.sound] native []

end Preview
end Midfall.CheckedGenerator.Coverage
