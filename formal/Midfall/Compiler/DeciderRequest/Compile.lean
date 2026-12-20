import Midfall.Compiler.DeciderRequest.Profile

/-! Executable decider request compiler. Every oracle-dependent result carries its public frame. -/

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

namespace Input

/-- Nothing in the test branch receives an exponent from the file. The
public-point branch never materializes a G2 exponent. The optional bytes
in either result are exactly the outstanding pairing request. -/
def generate (q : Input) (fuel : Nat) (t : Target) : Option (Option Bytes × Build) :=
  if q.preflight t then
    match q.setup with
    | none => (Compact.testGenerate fuel (q.seed t) t).map fun j => (none,j)
    | some (xs,p) =>
      ((q.publicInput t xs p).pendingGenerate fuel t).map fun (y,j) => (some y,j)
  else none

theorem generated_frame (h : q.generate fuel t = some (f,job)) : f = q.frame := by
  unfold generate at h
  split at h
  · split at h
    · rename_i hs
      obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp h
      exact (congrArg Prod.fst he).symm.trans (frame_test hs).symm
    · rename_i xs p hs
      obtain ⟨⟨y,j⟩,hj,he⟩ := Option.map_eq_some_iff.mp h
      have hf : some y = f := congrArg Prod.fst he
      exact hf.symm.trans ((congrArg some (Compact.Public.pending_generate_frame hj).1).trans
        (frame_public hs t).symm)
  contradiction

theorem generate_eq (h : q.Denotes t gi) (hf : Positive q.frame) (fuel : Nat) :
    q.generate fuel t = (Decider.generate fuel gi t).map fun j => (q.frame,j) := by
  unfold generate
  split
  · unfold Denotes at h
    cases hs : q.setup with
    | none =>
      rw [hs] at h
      subst gi
      rw [frame_test hs]
      exact congrArg (Option.map (fun j => (none,j)))
        (Compact.test_generate_eq fuel (q.seed t) t)
    | some a =>
      rcases a with ⟨xs,p⟩
      rw [hs] at h
      obtain ⟨s,hu,rfl⟩ := h
      rw [frame_public hs t,Positive] at hf
      have ht := (q.publicInput t xs p).attested_iff.mp hf
      rw [frame_public hs t]
      dsimp only
      rw [Compact.Public.pending_generate_eq ht hu,Option.map_map]
      rfl
  · rename_i hb
    rw [inadmissible h hb]
    rfl

end Input

/-- A candidate build and its required public attestation, if any. -/
def generate (fuel : Nat) (bs : Bytes) (t : Target) : Option (Option Bytes × Build) :=
  (decode bs).bind fun q => q.generate fuel t

/-- Optional resource policy for clients reading untrusted request files.
Check the supplied maximum domain exponent before constructing the
2^k-element test setup or running any generation pass. -/
def bounded (maxK fuel : Nat) (bs : Bytes) (t : Target) : Option (Option Bytes × Build) := do
  let q ← decode bs
  if q.key.domain.k ≤ maxK then q.generate fuel t else none

/-- Candidate artifacts only. Obtain any required oracle input with
`frameOf` or use `generate` to receive it in the same result. -/
def emit (fuel : Nat) (bs : Bytes) (t : Target) : Option Files :=
  (generate fuel bs t).map fun j => j.2.files

/-- Exact file identity. The separate `Positive` condition for a public
setup certifies the pairing response, independently of file identity. -/
def check (fuel : Nat) (bs : Bytes) (t : Target) (files : Files) : Bool :=
  decide (emit fuel bs t = some files)

@[simp] theorem generate_encode (q : Input) :
    generate fuel (encode q) t = q.generate fuel t := by simp [generate]

theorem generate_iff :
    generate fuel bs t = some (f,job) ↔ ∃ q, encode q = bs ∧ q.generate fuel t = some (f,job) := by
  simp only [generate,Option.bind_eq_some_iff,decode_iff]

theorem bounded_iff : bounded maxK fuel bs t = some (f,job) ↔
    ∃ q, encode q = bs ∧ q.key.domain.k ≤ maxK ∧ q.generate fuel t = some (f,job) := by
  constructor
  · intro h
    obtain ⟨q,hq,hr⟩ := Option.bind_eq_some_iff.mp h
    split at hr
    · exact ⟨q,decode_iff.mp hq,by assumption,hr⟩
    contradiction
  · rintro ⟨q,rfl,hk,hg⟩
    simp [bounded,hk,hg]

theorem bounded_ok (h : bounded maxK fuel bs t = some (f,job)) :
    generate fuel bs t = some (f,job) := by
  obtain ⟨q,hq,_,hg⟩ := bounded_iff.mp h
  exact generate_iff.mpr ⟨q,hq,hg⟩

theorem bounded_eq (h : q.key.domain.k ≤ maxK) :
    bounded maxK fuel (encode q) t = generate fuel (encode q) t := by simp [bounded,h]

theorem exceeds (h : maxK < q.key.domain.k) :
    bounded maxK fuel (encode q) t = none := by simp [bounded,Nat.not_le_of_lt h]

theorem refused (h : decode bs = none) :
    generate fuel bs t = none ∧ bounded maxK fuel bs t = none ∧ check fuel bs t files = false := by
  simp [bounded,generate,check,emit,h]

theorem generated_frame (h : generate fuel bs t = some (f,job)) : frameOf bs = some f := by
  obtain ⟨x,rfl,hx⟩ := generate_iff.mp h
  rw [frameOf,decode_encode,Option.map_some,Input.generated_frame hx]

theorem files_iff : check fuel bs t files = true ↔
    ∃ f job, generate fuel bs t = some (f,job) ∧ job.files = files := by
  rw [check,decide_eq_true_eq,emit,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨f,j⟩,h,e⟩
    exact ⟨f,j,h,e⟩
  · rintro ⟨f,j,h,e⟩
    exact ⟨(f,j),h,e⟩

theorem exact_files (h : generate fuel bs t = some (f,job)) :
    check fuel bs t files = true ↔ files = job.files := by
  rw [check,decide_eq_true_eq,emit,h,Option.map_some,Option.some.injEq,eq_comm]

#assert_axioms Input.generated_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms generate_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms bounded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms bounded_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms bounded_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms exceeds [propext, Classical.choice, Quot.sound] native []
#assert_axioms refused [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_files [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

