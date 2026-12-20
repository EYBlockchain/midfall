import Midfall.Compiler.Backend.Release
import Midfall.Assumptions.TwoAdicity
import Midfall.Compiler.Public.Build
import Midfall.Compiler.Public.Pinned

/-!
A deliberately small example of the supported protocol. The gate
q(A(0) + A(1)) uses one selector and one advice column at two
rotations. The fixed commitment is to the constant selector one.
Both committed and public instances are zero.

For testing only. The public SRS uses τ = 1, a point in the size-eight
domain. Only L₀(τ) is nonzero, so the first basis point is the
generator and all remaining points are infinity. Never deploy this SRS.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example

private def le48 (n : Nat) := bytesToNats (natToBytesLE n 48)

def codecs : VkPointCodecs G₁z G2fold where
  g1Repr q :=
    let (x, y) := g1zPair q
    if x == 0 && y == 0 then ⟨none, true⟩ else ⟨some (le48 x, le48 y), false⟩
  g2Repr q :=
    let bs := g2foldToEip q
    let limb (n : Nat) := le48 (bytesToNatBE (bs.extract (n * 64) ((n+1) * 64)))
    if q == 1 then ⟨none, true⟩ else ⟨some ((limb 0, limb 1), (limb 2, limb 3)), false⟩

def gate : Gate (Fr r) :=
  { name := "g", constraintNames := #["c"],
    polys := #[Expression.product
      (Expression.fixed { index := some 0, columnIndex := 0, rotation := .cur })
      (Expression.sum
        (Expression.advice { index := some 0, columnIndex := 0, rotation := .cur, phase := ⟨0⟩ })
        (Expression.advice { index := some 1, columnIndex := 0, rotation := .next, phase := ⟨0⟩ }))],
    queriedSelectors := #[{ index := 0, isSimple := true }], queriedCells := #[] }

def cs : ConstraintSystem (Fr r) :=
  { ConstraintSystem.default (F := Fr r) with
    numAdviceColumns := 1, adviceColumnPhase := #[⟨0⟩],
    numInstanceColumns := 2, numFixedColumns := 1,
    selectorFlags := #[{ isSimple := true, colIdx := some 0 }],
    fixedQueries := #[({ index := 0, columnType := Any.fixed }, Rotation.cur)],
    adviceQueries := #[({ index := 0, columnType := Any.adviceFirst }, Rotation.cur),
      ({ index := 0, columnType := Any.adviceFirst }, Rotation.next)],
    instanceQueries := #[({ index := 0, columnType := Any.instance }, Rotation.cur),
      ({ index := 1, columnType := Any.instance }, Rotation.cur)],
    gates := #[gate] }

def domain : EvaluationDomain (Fr r) :=
  match EvaluationDomain.new frFc 3 3 with
  | .ok d => d
  | .error _ =>
    { n := 0, k := 0, extendedK := 0, omega := 0, omegaInv := 0, extendedOmega := 0,
      extendedOmegaInv := 0, gCoset := 0, gCosetInv := 0, quotientPolyDegree := 0,
      ifftDivisor := 0, extendedIfftDivisor := 0, tEvaluations := #[], barycentricWeight := 0 }

def vk : VerifyingKey (Fr r) G₁z :=
  { domain := domain, fixedCommitments := #[g1zGen], permutation := ⟨#[]⟩,
    cs := cs, csDegree := 3, transcriptRepr := 7 }

def flags : RenderFlags :=
  { separate := true, trace := false, gasCheckpoints := false,
    externalQuotient := false, expectedQuotient := none, provenance := none }

def srs : ParamsKZG G₁z G2fold :=
  { gLagrange := g1zGen :: List.replicate (domain.n - 1) 1
    g2 := g2foldExp 1
    sG2 := g2foldExp 1 }

def delta : Fr r :=
  0x08634d0aa021aaf843cab354fabb0062f6502437c6a09c006c083479590189d7

def input : Input :=
  { E := { g1 := g1CodecC, field := Release.Pinned.field, delta := delta, fewerPointSetsRuntime := false }
    encG2 := g2foldToEip, vk := vk, srs := srs, codecs := codecs
    cfg := GeneratorConfig.new 1 1, flags := flags, features := "truncated-challenges"
    frDelta := hashHex delta.val }

/-- Advice, two quotient limbs, three scalar evaluations, F, two
multipoint evaluations and the final opening π. All scalars and
commitments before π are zero. -/
def proof (π : G₁z) : Bytes :=
  let z := g1CodecC.toCompressed 1
  z ++ z ++ z ++ natToBytesLE 0 96 ++ z ++ natToBytesLE 0 64 ++ g1CodecC.toCompressed π

def params : ParamsVerifierKZG G₁z G2fold := ParamsVerifierKZG.ofParams input.srs.g2 input.srs.sG2

def native (p : Bytes) :=
  verifyNative (Gₜ := G₁z) input.E Features.solidity params vk #[0] p

/-- All public checks before actual generator invocation. -/
theorem admissible : Release.admissible input = true := by
  have h : profileCheck input = true := by
    unfold profileCheck
    rw [Bool.and_eq_true]
    refine ⟨by decide +kernel, List.all_eq_true.mpr ?_⟩
    exact fun Q _ => points input Q
  unfold Release.admissible
  rw [h]
  decide +kernel

theorem installed : install input = input := rfl

theorem empty_rejected : ¬Native input Bytes.empty #[0] := by
  have h : (native Bytes.empty).isOk = false := by decide +kernel
  intro hn
  change native Bytes.empty = .ok () at hn
  rw [hn] at h
  contradiction

/-- Both generators produce their own plan and verifier on this input.
The full post-generation validations run separately in `test`. -/
theorem generated :
    (∃ o, Generates input o) ∧ (∃ o, Direct.generate input = .ok o) := by
  have hq : (Midfall.Generator.Certified.generate input).isOk = true := by decide +kernel
  have hd : (Direct.generate input).isOk = true := by decide +kernel
  constructor
  · cases h : Midfall.Generator.Certified.generate input with
    | ok o => exact ⟨o,h⟩
    | error e => rw [h] at hq; contradiction
  · cases h : Direct.generate input with
    | ok o => exact ⟨o,rfl⟩
    | error e => rw [h] at hd; contradiction

#assert_axioms admissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms empty_rejected [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []

/-- Compare wire data on the exact artifacts returned by `Release.compilePair`.
These checks are executable regression tests. The proofs above and the
public compiler correctness theorem do not rely on the test result. -/
def test : Bool := Id.run do
  let some (q,d) := Release.compilePair 20000 input | return false
  let .qvm _ := q.bundle.base | return false
  let .direct _ _ := d.bundle.base | return false
  let good := proof 1
  let bad := proof g1zGen
  let call := fun (a : Release.Artifact) p =>
    LoweringV3.calldataOfV3 (a.render input) p #[0]
  let .ok qg := call q good | return false
  let .ok dg := call d good | return false
  let .ok qb := call q bad | return false
  let .ok db := call d bad | return false
  return good.size == 400 && bad.size == 400 &&
    (native good).isOk && !(native bad).isOk && !(native Bytes.empty).isOk &&
    qg.size == 964 && qb.size == 964 && qg == dg && qb == db && qg != qb &&
    q.files.1 != d.files.1 && q.files.2.size > 0 && d.files.2.size > 0

end Example
end Midfall.CheckedGenerator.Backend
