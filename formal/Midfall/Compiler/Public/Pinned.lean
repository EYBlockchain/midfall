import Midfall.Compiler.Public.Both
import Midfall.Compiler.Backend.Laws
import Midfall.Assumptions.TwoAdicity

/-! An executable typed-input profile with all mathematical hypotheses discharged. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Release.Pinned

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances Midfall.Assumptions YulSemantics.EVM
open Solidity (Mode Context Run Yes No Exact SourceYes fresh)
open Solidity.Interface (Deployment Initialized)
open Midfall.Yul.Bridge (Obs)

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))



def version := "midfall-solidity-0.8.30-fold-v1"

/-- The public-scalar instance uses the deployment field and real G1
codec, with G2 elements represented by exponents. For test setups only. -/
structure Request where
  key : VerifyingKey (Fr r) G₁z
  basis : List G₁z
  sG2 : G2fold
  instances : Nat
  tag : Option Word256 := none

/-- The root obtained from the same generator 7 as DELTA. Matching a
single small evaluation domain leaves the higher roots undetermined. -/
def field : FieldConsts (Fr r) :=
  {frFc with rootOfUnity := 0x16a2a19edfe81f20d09b681922c813b4b63683508c2280b93829971f439f0d2b}

theorem field_root : field.rootOfUnity = 7 ^ ((r - 1) / 2^32) := by decide +kernel

def delta : Fr r :=
  0x08634d0aa021aaf843cab354fabb0062f6502437c6a09c006c083479590189d7

def env : VerifierEnv r G₁z G2fold G₁z :=
  { g1 := g1CodecC, field := field, delta := delta, fewerPointSetsRuntime := false }

theorem delta_eq : delta = 7 ^ (2^32 : Nat) := by decide +kernel

theorem field_valid : field.IsWellFormed :=
  FieldConsts.isWellFormed_of (by decide) (by decide +kernel) (by decide +kernel)
    frZeta_cube frZeta_ne_one (by decide)

private def le48 (n : Nat) := bytesToNats (natToBytesLE n 48)

def codecs : VkPointCodecs G₁z G2fold where
  g1Repr q :=
    let (x,y) := g1zPair q
    if x == 0 && y == 0 then ⟨none,true⟩ else ⟨some (le48 x,le48 y),false⟩
  g2Repr q :=
    let bs := g2foldToEip q
    let limb (n : Nat) := le48 (bytesToNatBE (bs.extract (n * 64) ((n+1) * 64)))
    if q == 1 then ⟨none,true⟩ else ⟨some ((limb 0,limb 1),(limb 2,limb 3)),false⟩

def Request.input (q : Request) : GenInput r G₁z G2fold G₁z :=
  { E := env, encG2 := g2foldToEip, vk := q.key
    srs := { gLagrange := q.basis, g2 := g2foldExp 1, sG2 := q.sG2 }
    codecs := codecs, cfg := GeneratorConfig.new q.instances 1
    flags := { separate := true, trace := false, gasCheckpoints := false
               externalQuotient := false, expectedQuotient := none, provenance := q.tag }
    features := "truncated-challenges", frDelta := hashHex delta.val }

def Request.verify (q : Request) (π : Bytes) (u : Array (Fr r)) :=
  verifyNative (Gₜ := G₁z) env Features.solidity
    (ParamsVerifierKZG.ofParams (g2foldExp 1) q.sG2) q.key u π

def generate (fuel : Nat) (q : Request) (m : Mode) := compile fuel q.input m

def check (fuel : Nat) (q : Request) (m : Mode) (files : Files) :=
  checkFiles fuel q.input m files

theorem laws (q : Request) : BackendLaws q.input Backend.product Backend.gas :=
  ⟨Backend.holds, Backend.codec, Backend.functional⟩

variable {q : Request} {fuel budget : Nat} {a x y : Artifact} {m : Mode}
  {W : ExecEnv} {addr : U256} {f : Files} {C : Context}

theorem correct (h : generate fuel q m = some a) :
    InputOK q.input ∧ Provenance fuel q.input m a ∧ ValidFor fuel q.input m a ∧
      Solidity.PublicAPI q.input a.out a.files Backend.product Backend.gas :=
  ⟨input h,provenance h,valid h,(source h).api (laws q)⟩

/-- No external codec, pairing or gas hypotheses remain in this model. -/
theorem accepted (h : check fuel q m f = true) (hw : W.callvalue = 0)
    (ha : addr.toNat < 2^160) :
    ∃ a C, generate fuel q m = some a ∧ a.files = f ∧
      Deployment q.input a.out f Backend.product Backend.gas W addr (wordToBytesBE addr)
        a.out.out.model.buildId C ∧
      (∀ π u, u.size = q.instances →
        (q.verify π u = .ok () ↔ ∃ cd, a.encode q.input π u = .ok cd ∧
          SourceYes (callsOf Backend.product) Backend.gas f.1 C cd)) ∧
      (∀ cd, SourceYes (callsOf Backend.product) Backend.gas f.1 C cd ↔
        ∃ π u, u.size = q.instances ∧ a.encode q.input π u = .ok cd ∧ q.verify π u = .ok ()) ∧
      Equivalent q.input a Backend.product Backend.gas C := by
  obtain ⟨a,hc,rfl⟩ := identity.mp h
  obtain ⟨d,e⟩ := (source hc).deploy (laws q) hw ha
  exact ⟨a,_,hc,rfl,d,e.native,e.caller,e⟩

theorem after (h : generate fuel q m = some a) {args : Bytes} {bid : U256}
    (hi : Initialized a.files Backend.product Backend.gas W addr args bid C) :
    Equivalent q.input a Backend.product Backend.gas C :=
  ((source h).initialized (laws q) hi).2

theorem pair (hq : generate fuel q .qvm = some x) (hd : generate budget q .direct = some y)
    {W₁ W₂ : ExecEnv} {a₁ a₂ : U256}
    (hw₁ : W₁.callvalue = 0) (hw₂ : W₂.callvalue = 0)
    (ha₁ : a₁.toNat < 2^160) (ha₂ : a₂.toNat < 2^160) :
    ∃ X Y, Deployment q.input x.out x.files Backend.product Backend.gas W₁ a₁
        (wordToBytesBE a₁) x.out.out.model.buildId X ∧
      Deployment q.input y.out y.files Backend.product Backend.gas W₂ a₂
        (wordToBytesBE a₂) y.out.out.model.buildId Y ∧
      Agreement q.input x y Backend.product Backend.gas X Y :=
  both hq hd (laws q) hw₁ hw₂ ha₁ ha₂


#assert_axioms field_root [propext, Classical.choice, Quot.sound] native []
#assert_axioms delta_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms field_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms after [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release.Pinned
