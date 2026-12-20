import Midfall.Compiler.Constructor.Pairing
import Midfall.Compiler.Constructor.Results

/-!
Only the wide MSM output overlaps a later identity input. Its
four-word assertion forces those 128 bytes to be zero even for an
untrusted response. Every other probe need only preserve the bytes
outside its output window.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {product : PairingProduct}
variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}


theorem Span.of_zero (h : loadWord s.memory p = 0) : Span s p [0] := by
  have he := Lowering.natToBytesBE_bytesToNatBE_of_size (bytesAt_size s p 32)
  have hv : bytesToNatBE (bytesAt s p 32) = (loadWord s.memory p).toNat :=
    LoweringV3.PcsRows.bytesToNatBE_readBytes_32 _ _
  rw [hv,h] at he
  apply Span.of_bytes (n := 32)
  rw [words_single,bytesNatBE_eq_natToBytesBE]
  exact he.symm

theorem zero4_span (h : zero4.eval s.memory = 0) : Span s scratch (List.replicate 4 0) := by
  change ((loadWord s.memory scratch ||| loadWord s.memory (scratch+32)) |||
    (loadWord s.memory (scratch+64) ||| loadWord s.memory (scratch+96))) = (0#256) at h
  simp only [BitVec.or_eq_zero_iff] at h
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := h
  exact ((Span.of_zero h0).append (Span.of_zero h1)).append
    ((Span.of_zero h2).append (Span.of_zero h3))

/-- The exact truth value of each probe's guards for the response on
its designated input. This predicate will be *proved*, not assumed,
for the BLS environment. It also lets the same execution theorem
describe aborts on incompatible precompile implementations. -/
def Responds (c : ExternalCalls) (l : Layout) (ok : Probe → Prop) : Prop :=
  ∀ (a : Probe) (s : EvmState), Span s (a.base l) (a.inputs l) →
    ∃ r, c.Call (a.request l s) s r ∧ (a.Passed (a.reply l s r) r ↔ ok a)

theorem answers (hl : l.Fits) (ha : Aligned gi) (hc : Honest gi product)
    (a : Probe) : a.Answered l product := by
  cases a with
  | inverse => exact Probe.inverse_answered l product
  | addZero => exact Probe.addZero_answered l ha hc
  | addGen => exact Probe.addGen_answered l ha hc
  | scaleGen => exact Probe.scaleGen_answered l ha hc
  | subgroup => exact Probe.subgroup_answered l product
  | cancel => exact Probe.cancel_answered l ha hc
  | twice => exact Probe.twice_answered l ha hc
  | wide => exact Probe.wide_answered hl product
  | identity => exact Probe.identity_answered l ha hc

theorem responds (hl : l.Fits) (ha : Aligned gi) (hc : Honest gi product) :
    Responds (callsOf product) l (fun _ => True) :=
  fun a s h => ⟨_, answers hl ha hc a s h, iff_true_intro (a.expected_passes l s)⟩

structure Effects (s t : EvmState) (a : Probe) : Prop where
  outside : Outside s t a.dest a.size
  wide : a = .wide → Span t scratch (List.replicate 4 0)

theorem Probe.effects {a : Probe} {resp : CallResponse}
    (h : a.Passed (a.reply l s resp) resp) :
    Effects s (a.after (a.reply l s resp)) a := by
  constructor
  · intro i hi
    exact (congrFun (a.after_unchanged _).2 i).trans (a.reply_outside l s resp i hi)
  · rintro rfl
    change resp.success = true ∧ word resp.returndata.length = word 128 ∧
      zero4.eval (Probe.wide.reply l s resp).memory = 0 at h
    exact (zero4_span h.2.2).preserve (Probe.wide.after_unchanged _).2

#assert_axioms responds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Probe.effects [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
