import Midfall.Compiler.Production.Delivery
import Midfall.Compiler.Production.Codegen
import Midfall.Compiler.Production.Downsize

/-! Check the leaf setup against an actual widened receipt. The leaf
certificate uses its original key, domain and Lagrange basis, never
those of the decider. One measured query suffices precisely because
the check recomputes the leaf's full frame and compares every byte. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance jointG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance jointG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Release (Pinned.Request)
open DeciderRequest (Model)
variable {x y : Ceremony.Input} {p : PairingProduct}
  {small bs : Bytes} {f : Option Bytes} {gi : Model} {l : Release.Pinned.Request}
  {fuel : Nat} {t : Decider.Target} {job : Decider.Build}
  {j : Delivery.Job} {b : Delivery.Receipt}

def compactLeaf (x : Ceremony.Input) : Compact.Public :=
  ⟨x.key,x.basis,x.point,x.context.cfg,x.context.flags⟩

theorem compact_leaf (x : Ceremony.Input) : (compactLeaf x).ceremony = x := rfl

/-- Linear scan of the leaf basis. The query is the exact receipt
pairing field. The decider uses its own independent compiler checks. -/
def checkKeys (x y : Ceremony.Input) (f : Bytes) : Bool :=
  aligned (header x) (header y) &&
    let a := (compactLeaf x).sums
    decide (a.baseSum = g1zGen ∧ (compactLeaf x).frame a = f)

def pairCheck (small bs : Bytes) (f : Option Bytes) : Bool :=
  match Ceremony.decode small, publicInput bs, f with
  | some x, some y, some query => checkKeys x y query
  | _, _, _ => false

/-- Optional stronger evidence on *every* retained prover power. -/
def fullPairCheck (small bs : Bytes) : Bool :=
  match Ceremony.decode small, publicInput bs with
  | some x, some y => checkDownsize x y
  | _, _ => false

theorem checkKeys_iff {query : Bytes} :
    checkKeys x y query = true ↔ aligned (header x) (header y) = true ∧
      x.basis.foldl (· * ·) 1 = g1zGen ∧ x.frame = query := by
  have a : x.basis.foldl (· * ·) 1 = (compactLeaf x).sums.baseSum :=
    (compactLeaf x).sums_ok.base
  simp only [checkKeys,Bool.and_eq_true,decide_eq_true_eq,Compact.Public.frame_eq (compactLeaf x).sums_ok,
    compact_leaf,a]

theorem pairCheck_iff :
    pairCheck small bs f = true ↔ ∃ x y, Ceremony.encode x = small ∧
      publicInput bs = some y ∧ aligned (header x) (header y) = true ∧
      x.basis.foldl (· * ·) 1 = g1zGen ∧ f = some x.frame := by
  constructor
  · intro h
    unfold pairCheck at h
    cases hx : Ceremony.decode small with
    | none => rw [hx] at h; contradiction
    | some x =>
      cases hy : publicInput bs with
      | none => rw [hx,hy] at h; contradiction
      | some y =>
        cases f with
        | none => rw [hx,hy] at h; contradiction
        | some query =>
          rw [hx,hy] at h
          obtain ⟨ha,hg,he⟩ := checkKeys_iff.mp h
          exact ⟨x,y,Ceremony.decode_iff.mp hx,rfl,ha,hg,congrArg some he.symm⟩
  · rintro ⟨x,y,rfl,hy,ha,hg,rfl⟩
    unfold pairCheck
    rw [Ceremony.decode_encode,hy]
    exact checkKeys_iff.mpr ⟨ha,hg,rfl⟩

theorem canonical_setup {s : G2fold} (h : x.Represents s) : Setup (x.typed s).input x :=
  ⟨rfl,rfl,rfl,h,rfl,rfl⟩

theorem coherent_of_answer {s : G2fold} (h : x.Represents s)
    (h₁ : x.basis.foldl (· * ·) 1 = g1zGen) (hm : Measured p x.frame) :
    Release.Coherent (x.typed s).input := by
  have hτ := (canonical_setup h).consistent hm
  unfold srsTauIsConsistent at hτ
  dsimp only at hτ
  exact ⟨h₁,rfl,congrArg Multiplicative.toAdd ((decideBool_eq_true_iff _).mp hτ)⟩

/-- Both exact inputs and their common attested query. The leaf need
not itself have a Solidity renderer or a compatible verifier ABI. -/
structure Joint (p : PairingProduct) (small bs : Bytes)
    (l : Release.Pinned.Request) (gi : Model) : Prop where
  leaf : Ceremony.Denotes small l
  inputs : ∃ x y, Ceremony.decode small = some x ∧ publicInput bs = some y ∧
    Setup l.input x ∧ Setup gi y
  common : Shared l.input gi
  frame : ∃ q, Ceremony.frameOf small = some q ∧ requestQuery bs = some q ∧ Measured p q

theorem Widened.joint (h : Widened p fuel bs t gi job)
    (ok : pairCheck small bs (requestQuery bs) = true) :
    ∃! l, Joint p small bs l gi := by
  obtain ⟨x,y,hx,hy,ha,hg,hf⟩ := pairCheck_iff.mp ok
  obtain ⟨z,hz,hq,hs,hm⟩ := h.attestation
  cases Option.some.inj (hz.symm.trans hy)
  have eq := Option.some.inj (hq.symm.trans hf)
  have m : Measured p x.frame := eq ▸ hm
  obtain ⟨s,⟨hp,_⟩,_⟩ := m.consistent
  have hd := Ceremony.decode_iff.mpr hx
  have he : Ceremony.Denotes small (x.typed s) := ⟨x,s,hd,hp,rfl⟩
  have hc := shared (canonical_setup hp) hs (coherent_of_answer hp hg m) h.certified.coherent ha
  exact ⟨_,⟨he,⟨_,_,hd,hz,canonical_setup hp,hs⟩,hc,
    ⟨x.frame,by rw [Ceremony.frameOf,hd]; rfl,hf,m⟩⟩,fun _ hk => hk.leaf.functional he⟩

theorem Delivered.joint (h : Delivered p j b gi job) (ok : pairCheck small j.input b.pairing = true) :
    ∃! l, Joint p small j.input l gi :=
  h.verified.joint (by rw [←h.receipt]; exact ok)

theorem Joint.full (h : Joint p small bs l gi) :
    fullPairCheck small bs = true ↔ Downsize l.input gi := by
  obtain ⟨x,y,hx,hy,hl,ho⟩ := h.inputs
  rw [fullPairCheck,hx,hy]
  exact checkDownsize_iff hl ho h.common.leafSetup h.common.outerSetup

theorem Joint.recheck (h : Joint p small bs l gi) :
    pairCheck small bs (requestQuery bs) = true := by
  obtain ⟨x,y,hx,hy,hl,ho⟩ := h.inputs
  obtain ⟨_,hf,hq,_⟩ := h.frame
  refine pairCheck_iff.mpr ⟨x,y,Ceremony.decode_iff.mp hx,hy,h.common.checked hl ho,?_,?_⟩
  · rw [←hl.basis]
    exact h.common.leafSetup.sum
  · rw [Ceremony.frameOf,hx,Option.map_some] at hf
    exact hq.trans hf.symm

/-- When a separate ordinary compiler receipt was used for the leaf,
it selects the same typed input as the setup-only leaf proof. -/
theorem Joint.leaf_receipt {a : Release.Artifact} {b' : Codegen.Receipt}
    {j' : Codegen.Job} {l' : Release.Pinned.Request} (h : Joint p j'.input bs l gi)
    (k : Base p j' b' l' a) : l = l' ∧ b'.pairing = requestQuery bs := by
  obtain ⟨q,hq,hq',_⟩ := h.frame
  obtain ⟨u,hu,hu',_⟩ := k.query
  exact ⟨h.leaf.functional k.denotes,hu.trans (hu'.symm.trans (hq.trans hq'.symm))⟩

#assert_axioms compact_leaf [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkKeys_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms coherent_of_answer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Widened.joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Delivered.joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms Joint.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Joint.recheck [propext, Classical.choice, Quot.sound] native []
#assert_axioms Joint.leaf_receipt [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

