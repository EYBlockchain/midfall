import Midfall.Compiler.Coverage.Payload.Header
import Midfall.Compiler.Coverage.Metadata

/-! Both input adapters select the same codecs and place every accumulator header scalar in one word. -/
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


def FitsEncoding (e : Option Generator.AccumulatorEncoding) : Prop :=
  ∀ a, e = some a → a.offset < 2 ^ 256 ∧ a.numLimbs < 2 ^ 256 ∧ a.numLimbBits < 2 ^ 256

structure Ground (gi : DeciderRequest.Model) : Prop where
  env : gi.E = Release.Pinned.env
  generator : gi.srs.g2 = g2foldExp 1
  encode : gi.encG2 = g2foldToEip
  geometry : FitsEncoding gi.cfg.accumulator
  single : gi.cfg.numCommittedInstances = 1
  quiet : gi.flags.trace = false
  separate : gi.flags.separate = true
  checkpoints : gi.flags.gasCheckpoints = false

theorem pinned (x : Release.Pinned.Request) : Ground x.input :=
  ⟨rfl,rfl,rfl,(fun _ h => by cases h),rfl,rfl,rfl,rfl⟩

theorem suffix (h : Advertised t q) : FitsEncoding q.cfg.accumulator := by
  intro a ha
  change (q.accOffset.map fun i => Generator.AccumulatorEncoding.new i 7 56) = some a at ha
  obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp ha
  have hs := h.carried
  unfold Suffix at hs
  rw [hn] at hs
  change n + 12 = q.instances at hs
  have hu := h.circuit.instances
  exact ⟨show n < 2^256 by omega,show 7 < 2^256 by decide,show 56 < 2^256 by decide⟩

theorem widened (h : Advertised t q) (hd : q.Denotes t gi) : Ground gi := by
  obtain ⟨_,hc,hf⟩ := hd.fields
  have hp : gi.E = Release.Pinned.env ∧ gi.srs.g2 = g2foldExp 1 ∧ gi.encG2 = g2foldToEip := by
    unfold DeciderRequest.Input.Denotes at hd
    split at hd
    · subst gi; exact ⟨rfl,rfl,rfl⟩
    · obtain ⟨_,_,rfl⟩ := hd; exact ⟨rfl,rfl,rfl⟩
  exact ⟨hp.1,hp.2.1,hp.2.2,by rw [hc]; exact suffix h,
    by rw [hc]; rfl,by rw [hf]; rfl,by rw [hf]; rfl,by rw [hf]; rfl⟩

def accPart (pv : PlanView) :=
  ((LoweringV3.payloadWord pv 7).toNat,(LoweringV3.payloadWord pv 8).toNat,
    (LoweringV3.payloadWord pv 9).toNat,(LoweringV3.payloadWord pv 10).toNat)

theorem acc_shape (h : Vk.Shape key pv.vk) (hg : FitsEncoding key.accEncoding) :
    accPart pv = accWordsOfEncoding key.accEncoding := by
  rw [accPart,header_word h (by decide),header_word h (by decide),
    header_word h (by decide),header_word h (by decide)]
  change ((BitVec.ofNat 256 (if key.accEncoding.isSome then 1 else 0)).toNat,
    (match key.accEncoding with | some e => BitVec.ofNat 256 e.offset | none => 0).toNat,
    (match key.accEncoding with | some e => BitVec.ofNat 256 e.numLimbs | none => 0).toNat,
    (match key.accEncoding with | some e => BitVec.ofNat 256 e.numLimbBits | none => 0).toNat) = _
  cases he : key.accEncoding with
  | none => rfl
  | some e =>
    obtain ⟨ha,hb,hc⟩ := hg e he
    simp [accWordsOfEncoding]
    exact ⟨ha,hb,hc⟩

end Payload


#assert_axioms Payload.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.widened [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.acc_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
