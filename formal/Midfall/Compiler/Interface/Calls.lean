import Midfall.Compiler.Interface.Contract

/-!
All public method observations. The size bound applies solely to
unvalued verifyProof calls. Rejection at Solidity dispatch and the
getters need no bound, key contents, or proof well-formedness.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs WorldEq Dialect)
open Midfall.CheckedGenerator.Direct (word)
open Midfall.CheckedGenerator.Source (Body Verifier)

variable {c : ExternalCalls} {gas : ExternalGas} {C : Context} {W world : ExecEnv}
  {cd src args suffix : Bytes} {v : Verifier} {out : CertOut} {o : Obs}
  {addr bid : U256} {product : PairingProduct} {res : Constructor.Result}
variable {files other : Parity.Files}
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ}

namespace PublicAPI

open Interface (Verifying Unknown CallResult Terminal)

theorem paid (h : PublicAPI gi out files product gas) (hw : C.world.callvalue ≠ 0) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) := by
  obtain ⟨_,hp,_⟩ := h.parsed
  exact nonpayable hp hw

theorem unknown (h : PublicAPI gi out files product gas) (hs : Unknown cd) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) := by
  obtain ⟨_,hp,_⟩ := h.parsed
  exact Interface.unknown hp hs

theorem short (h : PublicAPI gi out files product gas) (hs : cd.size < 4) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) :=
  h.unknown (Interface.short_unknown hs)

theorem malformed (h : PublicAPI gi out files product gas)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) (hb : ¬ Bounds cd) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) := by
  obtain ⟨_,hp,_⟩ := h.parsed
  exact Interface.malformed hp hs hb

theorem getters (h : PublicAPI gi out files product gas) (hw : C.world.callvalue = 0) :
    (bytesTake cd 0 4 = some buildSelector →
      (Run (callsOf product) gas files.1 C cd o ↔
        o = returns (fresh C.world cd) out.out.model.buildId)) ∧
    (bytesTake cd 0 4 = some authorizedSelector →
      (Run (callsOf product) gas files.1 C cd o ↔
        o = returns (fresh C.world cd) C.authorized)) := by
  obtain ⟨_,hp,hpin⟩ := h.parsed
  rw [← Interface.pinned_id hpin]
  exact Solidity.getters hp hw

theorem build (h : PublicAPI gi out files product gas) (hw : C.world.callvalue = 0) :
    Run (callsOf product) gas files.1 C (buildSelector ++ suffix) o ↔
      o = returns (fresh C.world (buildSelector ++ suffix)) out.out.model.buildId :=
  (h.getters hw).1 (Interface.build_suffix _)

theorem authorized (h : PublicAPI gi out files product gas) (hw : C.world.callvalue = 0) :
    Run (callsOf product) gas files.1 C (authorizedSelector ++ suffix) o ↔
      o = returns (fresh C.world (authorizedSelector ++ suffix)) C.authorized :=
  (h.getters hw).2 (Interface.authorized_suffix _)

theorem verify (h : PublicAPI gi out files product gas) (hw : C.world.callvalue = 0)
    (hC : C.Matches out) (hs : suffix.size + 4 < 2^36) :
    Exact (fresh C.world (fnSigVerifyProof ++ suffix))
      (Run (callsOf product) gas files.1 C (fnSigVerifyProof ++ suffix))
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 (fnSigVerifyProof ++ suffix)) := by
  refine h.runtime ⟨Interface.verify_suffix _,?_⟩ hw hC
  rw [ByteArray.size_append,show fnSigVerifyProof.size = 4 by decide +kernel]
  omega

theorem dispatch (h : PublicAPI gi out files product gas)
    (hv : Verifying C cd → C.Matches out ∧ cd.size < 2^36) :
    CallResult out C cd (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) := by
  unfold CallResult
  split
  · rename_i hsel
    exact h.runtime ⟨hsel.2,(hv hsel).2⟩ hsel.1 (hv hsel).1
  · rename_i hn
    obtain ⟨_,hp,hpin⟩ := h.parsed
    exact fun _ => Interface.other_iff hp hpin hn

theorem calls (h : PublicAPI gi out files product gas) (hC : C.Matches out) (hs : cd.size < 2^36) :
    CallResult out C cd (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.dispatch fun _ => ⟨hC,hs⟩

theorem total (h : PublicAPI gi out files product gas) (hC : C.Matches out) (hs : cd.size < 2^36) :
    Terminal C cd (Run (callsOf product) gas files.1 C cd) :=
  (h.calls hC hs).terminal

/-- Only calldata that actually enters the verifier may need the
deployed world and size conditions for this termination result. -/
theorem terminates (h : PublicAPI gi out files product gas)
    (hv : Solidity.dispatch C.world.callvalue cd = .verify → C.Matches out ∧ cd.size < 2^36) :
    Terminal C cd (Run (callsOf product) gas files.1 C cd) := by
  by_cases hsel : Verifying C cd
  · by_cases hb : Bounds cd
    · have hpre := hv ((dispatch_iff _ _).mpr ⟨hsel.1,hsel.2,hb⟩)
      exact h.total hpre.1 hpre.2
    · exact ⟨_,fun _ => h.malformed hsel.2 hb,rfl,(invalid_no _).2.2,rfl⟩
  · exact (h.dispatch fun hs => False.elim (hsel hs)).terminal

#assert_axioms paid [propext, Classical.choice, Quot.sound] native []
#assert_axioms unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms short [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms getters [propext, Classical.choice, Quot.sound] native []
#assert_axioms build [propext, Classical.choice, Quot.sound] native []
#assert_axioms authorized [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms total [propext, Classical.choice, Quot.sound] native []
#assert_axioms terminates [propext, Classical.choice, Quot.sound] native []

end PublicAPI

end Midfall.CheckedGenerator.Solidity

