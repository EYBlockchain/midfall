import Midfall.Compiler.Compact.Coherence
import Midfall.Compiler.Compact.PublicKey
import Midfall.Compiler.Compact.PublicCheck

/-! An executable pending public-setup plan includes the exact attestation
request. Once a positive answer for those bytes is provided, there is
one mathematical interpretation, the full decider plan agrees, and the
generator's SRS checks, key and environment checks hold. No claim is
made about the provenance or secrecy of a trusted ceremony. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance publicPlanG₁ : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance publicPlanG₂ : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Public

variable {q : Public} {a : Sums G₁z} {s : G2fold}


open Solidity (Bundle Artifact Mode)
open Decider (Target)
variable {t : Target} {b : Bundle} {f : Bytes}

def lower (q : Public) (a : Sums G₁z) (m : Mode) (rel : Bool := false) : Option Artifact :=
  match m with
  | .qvm => (if rel then q.arithmetic a else q.vm a).toOption.map Artifact.qvm
  | .direct => do
    let o ← (q.direct a rel).toOption
    let fs ← Direct.parse o.build
    if decide (Direct.Specific o) then some (.direct o fs) else none

theorem lower_eq (h : q.Matches a) (hτ : q.Attested) (hs : q.Represents s) (m : Mode) (rel : Bool := false) :
    q.lower a m rel = Decider.lower (q.model s) m rel := by
  cases m with
  | qvm => rw [lower,vm_eq h hτ hs,arithmetic_eq h hτ hs]; rfl
  | direct => rw [lower,direct_eq h hτ hs rel]; rfl

def plan (q : Public) (a : Sums G₁z) (m : Mode) (rel : Bool := false) : Option Bundle := do
  let art ← q.lower a m rel
  let b ← Decider.assemble q.context art
  if q.fits art then some b else none

theorem plan_eq (h : q.Matches a) (hτ : q.Attested) (hs : q.Represents s) (m : Mode) (rel : Bool := false) :
    q.plan a m rel = Decider.plan (q.model s) m rel := by
  rw [plan,lower_eq h hτ hs m rel,funext (assemble_eq q s),funext (fits_eq hs)]
  rfl

/-- A candidate and its required attestation. Merely producing a candidate
does not establish that the public G2 point is consistent with this basis. -/
def pending (q : Public) (t : Target) : Option (Bytes × Bundle) :=
  if Decider.admitInput q.context t then
    let a := q.sums
    (q.plan a t.mode).map fun b => (q.frame a,b)
  else none

theorem pending_eq (hτ : q.Attested) (hs : q.Represents s) (t : Target) :
    q.pending t =
      if Decider.admitInput (q.model s) t then
        (Decider.plan (q.model s) t.mode).map fun b => (q.attestation,b)
      else none := by
  rw [pending,admit_eq q s]
  dsimp only
  rw [plan_eq q.sums_ok hτ hs]
  rfl

theorem pending_frame (hp : q.pending t = some (f,b)) :
    f = q.attestation ∧ f.size = 768 := by
  unfold pending at hp
  split at hp
  · obtain ⟨_,_,h⟩ := Option.map_eq_some_iff.mp hp
    have hf : f = q.attestation := (congrArg Prod.fst h).symm
    exact ⟨hf,hf.symm ▸ q.frame_size⟩
  contradiction

private theorem selected {A B : Type} {x : Option B} {a f : A} {b : B} {guard : Bool}
    (hp : (if guard then x.map (fun b => (a,b)) else none) = some (f,b)) :
    guard = true ∧ x = some b := by
  split at hp
  · rename_i ha
    obtain ⟨_,hb,h⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨ha,hb.trans (congrArg some (congrArg Prod.snd h))⟩
  contradiction

private theorem pending_data (hp : q.pending t = some (f,b))
    (hτ : q.Attested) (hs : q.Represents s) :
    Decider.admitInput (q.model s) t = true ∧ Decider.plan (q.model s) t.mode = some b :=
  selected (a := q.attestation) (f := f) ((pending_eq hτ hs t).symm.trans hp)

theorem pending_ok (hp : q.pending t = some (f,b)) (hf : Backend.product f = true) :
    ∃! s, q.Represents s ∧ Decider.InputOK (q.model s) t ∧
      Decider.plan (q.model s) t.mode = some b ∧ Decider.Plan (q.model s) t.mode b ∧
      Release.Coherent (q.model s) := by
  rw [(pending_frame hp).1] at hf
  have hτ := q.attested_iff.mp hf
  obtain ⟨s,⟨hs,_⟩,_⟩ := represent hτ
  obtain ⟨ha,hb⟩ := pending_data hp hτ hs
  have hplan := Decider.planned hb
  exact ⟨s,⟨hs,Decider.admit_ok ha,hb,hplan,Compact.coherent hplan⟩,
    fun _ hu => Ceremony.Input.unique hu.1 hs⟩

/-- A client may call the external pairing oracle immediately. The
soundness theorem only needs its answer on the queried positive frame. -/
def reviewed (q : Public) (t : Target) (oracle : Bytes → Bool) : Option Bundle := do
  let (f,b) ← q.pending t
  if oracle f then some b else none

theorem reviewed_ok {oracle : Bytes → Bool} (hp : q.reviewed t oracle = some b)
    (h : oracle q.attestation = true → Backend.product q.attestation = true) :
    ∃! s, q.Represents s ∧ Decider.InputOK (q.model s) t ∧
      Decider.plan (q.model s) t.mode = some b ∧ Decider.Plan (q.model s) t.mode b ∧
      Release.Coherent (q.model s) := by
  obtain ⟨⟨f,b'⟩,hbody,hb⟩ := Option.bind_eq_some_iff.mp hp
  dsimp only at hb
  split at hb
  · rename_i ho
    cases hb
    rw [(pending_frame hbody).1] at ho hbody
    exact pending_ok hbody (h ho)
  contradiction

end Public

#assert_axioms Public.lower_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.pending_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.pending_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.pending_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.reviewed_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
