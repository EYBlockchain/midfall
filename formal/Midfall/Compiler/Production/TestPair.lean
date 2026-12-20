import Midfall.Compiler.Production.TestProfile
import Midfall.Compiler.Backend.Example

/-! A closed, disposable τ = 1 setup at k = 20 and its exact downsize at
k = 19. This setup test uses the degree-three example circuit with
domains from the native constructor. It makes no claim about acceptance
of a particular IVC proof or the origin of a production ceremony. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance testPairG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance testPairG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace PublicTest.Pair

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def upper := EvaluationDomain.new frFc 3 20
def lower := EvaluationDomain.new frFc 3 19

private theorem upper_ok : upper.toOption.isSome = true := by decide +kernel
private theorem lower_ok : lower.toOption.isSome = true := by decide +kernel

def d20 := upper.toOption.get upper_ok
def d19 := lower.toOption.get lower_ok

private theorem domain_eq {d : Except Fault (EvaluationDomain (Fr r))}
    (h : d.toOption.isSome = true) : d = .ok (d.toOption.get h) := by
  cases d with
  | ok v => rfl
  | error => contradiction

theorem domains :
    upper = .ok d20 ∧ lower = .ok d19 ∧ d20.k = 20 ∧ d19.k = 19 ∧
    d20.n = 2^d20.k ∧ d19.n = 2^d19.k ∧ d20.omega^2 = d19.omega := by
  exact ⟨domain_eq upper_ok,domain_eq lower_ok,by decide +kernel⟩

def point : Ceremony.Point :=
  ⟨(g2foldFrame (g2foldExp 1)).1,Ceremony.readG2_point _⟩

def setupAt (d : EvaluationDomain (Fr r)) (n : Nat) : Ceremony.Input :=
  ⟨{Backend.Example.vk with domain := d},Compact.testBasis g1zGen d.k,point,n,none⟩

theorem closed_at {d : EvaluationDomain (Fr r)} (hd : d.n = 2^d.k) (n : Nat) :
    Closed (setupAt d n) (g2foldExp 1) := by
  have hs : (setupAt d n).Represents (g2foldExp 1) := rfl
  have ht : srsTauCommitment (setupAt d n).basis (setupAt d n).key.domain.getOmega = g1zGen :=
    (Compact.test_matches g1zGen d.k d.getOmega).tau
  have hm : multiple (g2foldExp 1) = g1zGen :=
    congrArg Additive.toMul (pairing_base g1zGen)
  have hp := (product_iff concrete hs).mpr (ht.trans hm.symm)
  exact closed hs (Compact.test_matches g1zGen d.k d.getOmega).base
    ((Ceremony.Input.attested_iff hs).mp hp) ⟨(Compact.test_length _ _).trans hd.symm,hd⟩

def leaf := setupAt d19 1
def decider := setupAt d20 16

def leafBytes := Ceremony.encode leaf
def deciderBytes := wideBytes decider (some 4)

noncomputable def leafRequest := leaf.typed (g2foldExp 1)
noncomputable def model (t : Decider.Target) := wideModel decider (some 4) t (g2foldExp 1)

theorem leaf_ok : Closed leaf (g2foldExp 1) :=
  closed_at domains.2.2.2.2.2.1 _

theorem decider_ok : Closed decider (g2foldExp 1) :=
  closed_at domains.2.2.2.2.1 _

theorem headers : aligned (header leaf) (header decider) = true := by
  refine aligned_iff.mpr ⟨leaf_ok.full,decider_ok.full,?_,rfl⟩
  change d19.k ≤ d20.k
  rw [domains.2.2.1,domains.2.2.2.1]
  decide

theorem common (t : Decider.Target) : Shared leafRequest.input (model t) :=
  shared (canonical_setup leaf_ok.point) (wide_setup decider_ok.point (some 4) t)
    leaf_ok.coherent (decider_ok.wide_coherent _ _) headers

theorem downsized (t : Decider.Target) : Downsize leafRequest.input (model t) :=
  test_downsize (k := d19.k) (m := d20.k)
    (canonical_setup leaf_ok.point) (wide_setup decider_ok.point (some 4) t) (common t) rfl rfl

theorem frames : leaf.frame = decider.frame :=
  (common .qvm).frames (canonical_setup leaf_ok.point) (wide_setup decider_ok.point _ _)

theorem joint (t : Decider.Target) :
    Joint Backend.product leafBytes deciderBytes leafRequest (model t) := by
  have h := leaf_ok.query
  rw [frames] at h
  exact ⟨leaf_ok.typed,⟨_,_,Ceremony.decode_encode _,wide_input _ _,canonical_setup leaf_ok.point,
    wide_setup decider_ok.point _ _⟩,common t,⟨_,h,wide_frame _ _,decider_ok.measured⟩⟩

theorem closed_pair :
    leaf.basis.length = 2^19 ∧ decider.basis.length = 2^20 ∧
    pairCheck leafBytes deciderBytes (some decider.frame) = true ∧
    fullPairCheck leafBytes deciderBytes = true ∧
    Downsize leafRequest.input (model .qvm) ∧
    matchesReply .publicTest endpoint (some decider.frame) (report decider) = true ∧
    Observed Backend.product (report decider) ∧ Represented (report decider) ∧
    Backend.product decider.frame = true := by
  have h := (joint .qvm).recheck
  rw [show requestQuery deciderBytes = some decider.frame from wide_frame _ _] at h
  exact ⟨(Compact.test_length g1zGen d19.k).trans (congrArg (fun n => 2^n) domains.2.2.2.1),
    (Compact.test_length g1zGen d20.k).trans (congrArg (fun n => 2^n) domains.2.2.1),
    h,(joint .qvm).full.mpr (downsized _),downsized _,decider_ok.matched,
    decider_ok.observed,decider_ok.represented,decider_ok.valid.1⟩

end PublicTest.Pair

#assert_axioms PublicTest.Pair.domains [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.closed_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.leaf_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.decider_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.headers [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.downsized [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.frames [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.joint [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Pair.closed_pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

