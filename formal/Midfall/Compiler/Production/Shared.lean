import Midfall.Compiler.Production.Request

/-! The setup relation used by both KZG verifiers. Check key dimensions
and the exact canonical generator and scaled point in both records.
It is deliberately separate from proving that all monomial powers in
one prover setup are a truncation of another. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance sharedG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance sharedG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open DeciderRequest (Model)
variable {leaf outer : Model} {x y : Ceremony.Input} {p : PairingProduct}

/-- Only publicly observable values. Consumers may compare an
independent export against `header` by exact equality. -/
structure Header where
  k : Nat
  n : Nat
  count : Nat
  generator : Bytes
  scaled : Bytes
  deriving DecidableEq

def header (x : Ceremony.Input) : Header :=
  ⟨x.key.domain.k,x.key.domain.n,x.basis.length,g2foldToEip (g2foldExp 1),x.point.bytes⟩

/-- Use log2 of the actual length here so an arbitrary claimed k
does not cause evaluation of an unbounded power of two. -/
def Header.check (h : Header) : Bool := decide
  (h.n = h.count ∧ h.k = h.count.log2 ∧ h.count = 2^h.count.log2 ∧
   h.generator = g2foldToEip (g2foldExp 1) ∧ h.scaled.size = 256)

/-- Compare dimensions and both canonical encodings byte for byte.
The caller also binds both headers to the actual decoded inputs. -/
def aligned (small large : Header) : Bool :=
  small.check && large.check && decide (small.k ≤ large.k ∧
    small.generator = large.generator ∧ small.scaled = large.scaled)

structure Full (x : Ceremony.Input) : Prop where
  length : x.basis.length = x.key.domain.n
  domain : x.key.domain.n = 2^x.key.domain.k

theorem header_iff : (header x).check = true ↔ Full x := by
  simp only [Header.check,header,decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hk,hp,_⟩
    exact ⟨hn.symm,by rw [hn,hk]; exact hp⟩
  · intro h
    have a := h.length.trans h.domain
    exact ⟨h.length.symm,by rw [a,Nat.log2_two_pow],by rw [a,Nat.log2_two_pow],
      trivial,g2PointBytes_size _⟩

theorem aligned_iff :
    aligned (header x) (header y) = true ↔
      Full x ∧ Full y ∧ x.key.domain.k ≤ y.key.domain.k ∧ x.point.bytes = y.point.bytes := by
  rw [aligned,Bool.and_eq_true,Bool.and_eq_true,header_iff,header_iff,decide_eq_true_eq]
  simp only [header,and_assoc,true_and]

/-- Shared setup at the verifier boundary. Coherence includes both
G1 checks for each key, at that key's own evaluation domain. -/
structure Shared (leaf outer : Model) : Prop where
  leafSetup : Release.Coherent leaf
  outerSetup : Release.Coherent outer
  leafBasis : leaf.srs.gLagrange.length = leaf.vk.domain.n
  outerBasis : outer.srs.gLagrange.length = outer.vk.domain.n
  leafDomain : leaf.vk.domain.n = 2^leaf.vk.domain.k
  outerDomain : outer.vk.domain.n = 2^outer.vk.domain.k
  size : leaf.vk.domain.k ≤ outer.vk.domain.k
  generator : leaf.srs.g2 = outer.srs.g2
  scaled : leaf.srs.sG2 = outer.srs.sG2
  canonical : leaf.encG2 = g2foldToEip ∧ outer.encG2 = g2foldToEip

theorem shared (l : Setup leaf x) (o : Setup outer y)
    (cl : Release.Coherent leaf) (co : Release.Coherent outer)
    (ha : aligned (header x) (header y) = true) : Shared leaf outer := by
  obtain ⟨sx,sy,hk,eq⟩ := aligned_iff.mp ha
  exact ⟨cl,co,by rw [l.basis,l.key]; exact sx.length,by rw [o.basis,o.key]; exact sy.length,
    by rw [l.key]; exact sx.domain,by rw [o.key]; exact sy.domain,by rw [l.key,o.key]; exact hk,
    l.generator.trans o.generator.symm,g2foldToEip_injective (l.point.symm.trans (eq.trans o.point)),
    l.encoding,o.encoding⟩

theorem Shared.checked (h : Shared leaf outer) (l : Setup leaf x) (o : Setup outer y) :
    aligned (header x) (header y) = true := by
  apply aligned_iff.mpr
  exact ⟨⟨by rw [←l.basis,←l.key]; exact h.leafBasis,by rw [←l.key]; exact h.leafDomain⟩,
    ⟨by rw [←o.basis,←o.key]; exact h.outerBasis,by rw [←o.key]; exact h.outerDomain⟩,
    by rw [←l.key,←o.key]; exact h.size,
    l.point.trans ((congrArg g2foldToEip h.scaled).trans o.point.symm)⟩

theorem Shared.parameters (h : Shared leaf outer) :
    Decider.parameters leaf = Decider.parameters outer := by
  unfold Decider.parameters
  rw [h.generator,h.scaled]

theorem Shared.encodings (h : Shared leaf outer) :
    leaf.encG2 leaf.srs.g2 = outer.encG2 outer.srs.g2 ∧
    leaf.encG2 leaf.srs.sG2 = outer.encG2 outer.srs.sG2 ∧
    leaf.encG2 leaf.srs.sG2⁻¹ = outer.encG2 outer.srs.sG2⁻¹ := by
  rw [h.canonical.1,h.canonical.2,h.generator,h.scaled]
  exact ⟨rfl,rfl,rfl⟩

theorem pairing_base (a : G₁z) :
    pairingC.e (Additive.ofMul a) (Additive.ofMul pairingC.g₂) = Additive.ofMul a := by
  change ((1 : ℕ) : ZMod blsR) • Additive.ofMul a = _
  rw [Nat.cast_one,one_smul]

theorem Shared.commitments (h : Shared leaf outer) :
    leaf.srs.gLagrange.foldl (· * ·) 1 = outer.srs.gLagrange.foldl (· * ·) 1 ∧
    srsTauCommitment leaf.srs.gLagrange leaf.vk.domain.getOmega =
      srsTauCommitment outer.srs.gLagrange outer.vk.domain.getOmega := by
  have hl := h.leafSetup.pairing
  have ho := h.outerSetup.pairing
  rw [h.scaled] at hl
  have eql := pairing_base (srsTauCommitment leaf.srs.gLagrange leaf.vk.domain.getOmega)
  have eqo := pairing_base (srsTauCommitment outer.srs.gLagrange outer.vk.domain.getOmega)
  exact ⟨h.leafSetup.sum.trans h.outerSetup.sum.symm,Additive.ofMul.injective (eql.symm.trans (hl.trans (ho.symm.trans eqo)))⟩

/-- Even the two exported setup queries are identical. This follows from
the shared setup equations, not from equality of basis lengths or keys. -/
theorem Shared.frames (h : Shared leaf outer) (l : Setup leaf x) (o : Setup outer y) :
    x.frame = y.frame := by
  have hs := (aligned_iff.mp (h.checked l o)).2.2.2
  rw [Ceremony.Input.frame,Ceremony.Input.frame,hs,←l.basis,←l.key,←o.basis,←o.key]
  exact congrArg (fun t => pairingFrame [(g1CodecC.toEip t,g2foldToEip (g2foldExp 1)),
    (g1CodecC.toEip g1zGen⁻¹,y.point.bytes)]) h.commitments.2

theorem Shared.domainLE (h : Shared leaf outer) : leaf.vk.domain.n ≤ outer.vk.domain.n := by
  rw [h.leafDomain,h.outerDomain]
  exact Nat.pow_le_pow_right (by decide) h.size

theorem scaled_mismatch {s t : G2fold} (hs : x.Represents s) (ht : y.Represents t) (hne : s ≠ t) :
    aligned (header x) (header y) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hne (g2foldToEip_injective (hs.symm.trans (((aligned_iff.mp h).2.2.2).trans ht)))

theorem generator_mismatch {a b : Header} (hne : a.generator ≠ b.generator) :
    aligned a b = false := by
  simp [aligned,hne]

theorem reverse_size {a b : Header} (hne : b.k < a.k) : aligned a b = false := by
  simp [aligned,Nat.not_le.mpr hne]

#assert_axioms header_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms aligned_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms shared [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.parameters [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.encodings [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairing_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.frames [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shared.domainLE [propext, Classical.choice, Quot.sound] native []
#assert_axioms scaled_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms generator_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms reverse_size [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

