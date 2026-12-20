import Midfall.Compiler.DeciderRequest.Compile
import Midfall.Compiler.Decider.Execution

/-! Checked binary requests denote a unique native verifier and the same complete build as the typed compiler. -/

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

theorem generate_eq (h : Denotes bs t gi) (hf : frameOf bs = some f) (ha : Positive f)
    (fuel : Nat) :
    generate fuel bs t = (Decider.generate fuel gi t).map fun j => (f,j) := by
  obtain ⟨q,rfl,hd⟩ := h
  rw [frameOf,decode_encode,Option.map_some,Option.some.injEq] at hf
  subst f
  exact (generate_encode q).trans (Input.generate_eq hd ha fuel)

theorem emit_eq (h : Denotes bs t gi) (ha : Attested bs) (fuel : Nat) :
    emit fuel bs t = Decider.emit fuel gi t := by
  obtain ⟨f,hf,hp⟩ := ha
  rw [emit,generate_eq h hf hp,Option.map_map]
  rfl

theorem check_eq (h : Denotes bs t gi) (ha : Attested bs) (fuel : Nat) (files : Files) :
    check fuel bs t files = Decider.check fuel gi t files := by
  rw [check,emit_eq h ha]
  rfl

theorem generated (h : generate fuel bs t = some (f,job)) (ha : Positive f)
    (hd : Denotes bs t gi) : Decider.generate fuel gi t = some job := by
  rw [generate_eq hd (generated_frame h) ha] at h
  obtain ⟨_,hx,he⟩ := Option.map_eq_some_iff.mp h
  exact hx.trans (congrArg some (congrArg Prod.snd he))

/-- The representative is a mathematical witness. No caller is asked
to provide the discrete logarithm of the public ceremony point. -/
structure Certified (fuel : Nat) (bs : Bytes) (t : Target) (gi : Model) (job : Build) : Prop where
  denotes : Denotes bs t gi
  attested : Attested bs
  generated : Decider.generate fuel gi t = some job
  coherent : Release.Coherent gi
  built : ∃ v, Decider.Built fuel gi t job v

theorem correct (h : generate fuel bs t = some (f,job)) (ha : Positive f) :
    ∃! gi, Certified fuel bs t gi job := by
  have ht : Attested bs := ⟨f,generated_frame h,ha⟩
  obtain ⟨gi,hd,_⟩ := resolve ht t
  have hg := generated h ha hd
  obtain ⟨hc,hb⟩ := Compact.generate_ok hg
  exact ⟨gi,⟨hd,ht,hg,hc,hb⟩,fun _ k => k.denotes.unique hd⟩

theorem bounded_correct (h : bounded maxK fuel bs t = some (f,job)) (ha : Positive f) :
    ∃! gi, Certified fuel bs t gi job ∧ gi.vk.domain.k ≤ maxK := by
  obtain ⟨gi,hg,_⟩ := correct (bounded_ok h) ha
  obtain ⟨x,hx,hk,_⟩ := bounded_iff.mp h
  obtain ⟨y,hy,hd⟩ := hg.denotes
  cases injective (hx.trans hy.symm)
  exact ⟨gi,⟨hg,hd.fields.1.symm ▸ hk⟩,fun _ h => h.1.denotes.unique hg.denotes⟩

theorem checked (h : check fuel bs t files = true) (ha : Attested bs) :
    ∃! gi, Denotes bs t gi ∧ Decider.check fuel gi t files = true ∧
      ∃ job, Certified fuel bs t gi job ∧ job.files = files := by
  obtain ⟨f,j,hg,hf⟩ := files_iff.mp h
  obtain ⟨g,he,hp⟩ := ha
  cases Option.some.inj (he.symm.trans (generated_frame hg))
  obtain ⟨gi,cert,_⟩ := correct hg hp
  have eq := check_eq cert.denotes cert.attested fuel files
  exact ⟨gi,⟨cert.denotes,eq.symm.trans h,j,cert,hf⟩,fun _ k => k.1.unique cert.denotes⟩

theorem Certified.exact_files (h : Certified fuel bs t gi job) (files : Files) :
    check fuel bs t files = true ↔ files = job.files := by
  rw [check_eq h.denotes h.attested]
  change decide ((Decider.generate fuel gi t).map Build.files = some files) = true ↔ _
  rw [decide_eq_true_eq,h.generated,Option.map_some,Option.some.injEq,eq_comm]

variable {C : Decider.Context}

theorem Certified.execute (h : Certified fuel bs t gi job)
    (hi : Decider.Installed job.out t.pin C) (hw : C.world.callvalue = 0) :
    Decider.Execution gi job Backend.product Backend.gas C :=
  Decider.execute h.generated h.denotes.laws (Decider.can_sample _ _) hi hw

theorem Certified.profile (h : Certified fuel bs t gi job) :
    ∃ q, encode q = bs ∧ gi.vk = q.key ∧ gi.cfg = q.cfg ∧ gi.flags = q.flags t ∧
      q.preflight t = true ∧ q.instances < 2^31 ∧
      (∀ i, q.accOffset = some i → i + 12 = q.instances) := by
  obtain ⟨q,hq,hd⟩ := h.denotes
  obtain ⟨_,hb⟩ := h.built
  have hn : gi.cfg.numInstances < 2^31 := hb.engine.suitable.2.2.1
  rw [hd.metadata.1] at hn
  exact ⟨q,hq,hd.fields.1,hd.fields.2.1,hd.fields.2.2,Input.preflight_ok hd hb,hn,
    fun _ he => hd.offset hb.engine.input.toAccepted he⟩

#assert_axioms generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms emit_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms bounded_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.profile [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

