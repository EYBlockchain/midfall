import Midfall.Proofs.Witness.Main
import Midfall.Statements
import Midfall.Proofs.Coverage.Main

/-!
# Midfall.Proofs.Witness.Headline: all the hypotheses of the main theorem can hold together

## Purpose
`CertifiedGenerator` says "if the generator returns contracts, they are linked, the six assumptions
about the world hold, no excluded event occurs and the free-memory pointer is low enough, then …".
This file shows that nothing in this list contradicts the rest.

## Main statements
* `calldataOf_ne_empty`: a calldata that carries a proof is not empty.
* `hypotheses_hold`: for every supported input whose points are points, all the hypotheses hold for
  some contracts, chain, mathematics and call.

## Proof strategy
The contracts exist by `Coverage`; the chain is one in which every address has the key's code; the
mathematics is that of `exists_faithful`; the call has no calldata, so no event can speak of it.

## Assumptions
None. **What it does not show**: a call that is accepted. For that one would need a valid proof.

## References
SPEC §2.4, §2.5, §2.6.
-/
set_option autoImplicit false
namespace Midfall.Witness
open YulSemantics YulSemantics.EVM
open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Spec Midfall.Lowering
open Midfall.Ir (Precompiles)

/-- A calldata that carries a proof is not empty: it starts with the four bytes of the selector.
    Proof: the first part of an append of byte strings that is empty is empty. -/
theorem calldataOf_ne_empty {G₁ : Type} (c : G1Codec G₁) (ms : List (Msg (Fr r) G₁))
    (inst : List Word256) : ByteArray.empty ≠ calldataOf c ms inst := by
  intro h
  have h4 : (Generator.bytesToNats Generator.fnSigVerifyProof).length = 4 := by decide
  have hs : ∀ l : List Nat, (Generator.bytesFromNats l).size = l.length := fun l => by
    change (l.map fun b => Nat.toUInt8 b).toArray.size = _
    rw [List.size_toArray, List.length_map]
  have h0 : 0 = (Generator.bytesFromNats _).size := congrArg ByteArray.size h
  rw [hs] at h0
  simp only [List.length_append, h4] at h0
  omega

/-- **All the hypotheses of `CertifiedGenerator` can hold together**, for every supported input
    with `RealPoints` (commitments and `g2` are points that the precompiles accept, of order `r`;
    `g2` is not infinity; `sG2` is a multiple of `g2`), and for every hash.

    What it does not say: that some call is accepted. The call here has no calldata. -/
theorem hypotheses_hold (H : Halo2.Hash) (I : GenInput) (hI : Supported I) (hP : RealPoints I) :
    ∃ (G₁ G₂ Gₜ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Group Gₜ)
      (_ : PrimeOrderWith G₁ r) (_ : PrimeOrderWith G₂ r) (_ : PrimeOrderWith Gₜ r)
      (_ : Module (ZMod r) (Additive G₁)) (_ : Module (ZMod r) (Additive G₂))
      (_ : Module (ZMod r) (Additive Gₜ)) (_ : AdmissiblePairing G₁ G₂ Gₜ)
      (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
      (params : ParamsVerifierKZG G₁ G₂) (product : PairingProduct) (P : Precompiles)
      (A : Artifacts) (fmp : U256) (W : ExecEnv) (call : Call),
      Midfall.gen H I = .ok A ∧ Linked A W ∧ E.dummyQueries = false ∧ RustConstants E ∧
        Decodes E c₂ I vk params ∧ G1CodecLaws E.g1 ∧ HonestPrecompiles P product ∧
        Eip2537.Holds E.g1 c₂ product ∧
        ¬ Reference.Excluded E H (Features.of I.render) params vk I.ni I.config.accumulator
          call.calldata ∧
        (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) := by
  obtain ⟨A, hA⟩ := Midfall.Proofs.Coverage.gen_coverage H I hI
  obtain ⟨G₁, G₂, Gₜ, _, _, _, _, _, _, _, _, _, _, E, c₂, vk, params, product, P,
    h1, h2, h3, h4, h5, h6⟩ := exists_faithful I hP
  refine ⟨G₁, G₂, Gₜ, _, _, _, _, _, _, _, _, _, _, E, c₂, vk, params, product, P, A, 0,
    { EvmState.init.env with
      extCodeOf := fun _ => 0xfe :: A.payload, immutable := fun _ => 2 },
    ⟨ByteArray.empty, 0, by decide⟩, hA,
    ⟨rfl, show (2 : U256).toNat % 2 ^ 160 ≠ 1 by decide⟩, h1, h2, h3, h4, h5, h6, ?_,
    fun _ => Nat.zero_le _⟩
  rintro (⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, ⟨_, _, h⟩, _⟩ | ⟨_, _, _, ⟨_, _, h⟩, _⟩)
  all_goals exact calldataOf_ne_empty _ _ _ h
end Midfall.Witness
