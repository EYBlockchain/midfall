import Midfall.Compiler.Compare.Run

/-! Exact native outcome for the three remaining paths. These lemmas
include the original byte verifier's full trailing-transcript check,
the precise panic or error, and the actual dual-MSM check. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compare

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Solidity (Bundle Stamped Protected viewOf Mode At Exact Rejects scope)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


variable {iw : Array Word256} {d : DualMSM FrR G₁ G₂ Gₜ} {qs : Array (VerifierQuery FrR G₁)}
    {e : Fault} {es : Direct.Terms r}


theorem native_eq (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃) :
    verify (renderOf gi b.base.output) inst ms =
      verifyShape (renderOf gi b.base.output).params (resume gi t₂ (Middle.linearize gi x)) := by
  rw [verify_eq, run_eq h]

theorem native_linear_error (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (he : Middle.linearize gi x = .error e) :
    verify (renderOf gi b.base.output) inst ms = .error e := by
  rw [native_eq h,he]
  rfl

theorem native_pcs_error (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs) (he : Opening.native gi qs t₂ = .error e) :
    verify (renderOf gi b.base.output) inst ms = .error (openingError e) := by
  rw [native_eq h,hl,resume,he]
  rfl

theorem native_iff (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs) (hp : Opening.native gi qs t₂ = .ok (d,t₃)) :
    verify (renderOf gi b.base.output) inst ms = .ok () ↔
      d.check (renderOf gi b.base.output).params = true := by
  rw [native_eq h,hl,resume,hp,Except.mapError]
  constructor
  · intro hv
    obtain ⟨d',t,he,_,hc⟩ := verifyShape_ok hv
    cases he
    exact hc
  · exact verifyShape_ok_of rfl h.complete

theorem linear_error (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (he : Middle.linearize gi x = .error e) :
    ¬ LeanAccepts (renderOf gi b.base.output) keccak256 cd := by
  rw [decoded_iff hd,native_linear_error h he]
  exact nofun

theorem pcs_error (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs) (he : Opening.native gi qs t₂ = .error e) :
    ¬ LeanAccepts (renderOf gi b.base.output) keccak256 cd := by
  rw [decoded_iff hd,native_pcs_error h hl he]
  exact nofun

theorem accepts_iff (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs) (hp : Opening.native gi qs t₂ = .ok (d,t₃)) :
    LeanAccepts (renderOf gi b.base.output) keccak256 cd ↔
      d.check (renderOf gi b.base.output).params = true :=
  (decoded_iff hd).trans (native_iff h hl hp)

#assert_axioms native_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_linear_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_pcs_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms pcs_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepts_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

