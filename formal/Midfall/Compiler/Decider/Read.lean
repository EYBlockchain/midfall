import Midfall.Compiler.Decider.Network
import Midfall.Compiler.Decider.Prefix

/-! Parser entry after the accumulator guard. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}
open Solidity (At Exact top)
open Midfall.Yul.Bridge (WorldEq Obs)
variable {s₀ w before : EvmState} {product : PairingProduct} {whole body : Body}
open Midfall.CheckedGenerator.Parser (Env Same applyAll expected FieldWords checks)
variable {addr : U256} {qe : Option U256}

/-- The optional guard leaves a new Yul variable in front of the original
locals. The parser is rechecked on the actual incoming variable stack. -/
def readVars (R : Render r G₁ G₂ Gₜ) : Parser.Vars :=
  if R.cfg.accumulator.isSome then ("acc_precompile_failed",.lit 0)::Parser.initial
  else Parser.initial

def entered (R : Render r G₁ G₂ Gₜ) (addr : U256) (qe : Option U256) : Parser.Concrete :=
  if R.cfg.accumulator.isSome then ("acc_precompile_failed",0)::live addr qe
  else live addr qe

theorem read_bindings (R : Render r G₁ G₂ Gₜ) (addr : U256) (qe : Option U256) (cd : Bytes) :
    Parser.bindings cd (locals addr qe) (readVars R) = entered R addr qe := by
  unfold readVars entered
  split <;> simp [Parser.bindings,Parser.initial,Parser.Atom.value,FieldWords,live]

def readCheck (fuel : Nat) (R : Render r G₁ G₂ Gₜ) :=
  match Parser.execute R.pv.memory.transcriptMptr fuel (readVars R)
      (.stmts (R.slice .transcriptParser)) with
  | none => false
  | some ρ =>
    decide (Parser.complete R.pv ρ) && decide (ρ.effects = expected R.vk R.plan R.pv) &&
      (Parser.get "quotientEvaluator" ρ.vars).isNone

structure ReadOK (fuel : Nat) (R : Render r G₁ G₂ Gₜ) (ρ : Parser.Result) : Prop where
  run : Parser.execute R.pv.memory.transcriptMptr fuel (readVars R)
    (.stmts (R.slice .transcriptParser)) = some ρ
  complete : Parser.complete R.pv ρ
  rows : ρ.effects = expected R.vk R.plan R.pv
  clear : Parser.get "quotientEvaluator" ρ.vars = none

theorem read_ok (ok : readCheck fuel R = true) : ∃ ρ, ReadOK fuel R ρ := by
  unfold readCheck at ok
  split at ok
  · contradiction
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
    exact ⟨_,by assumption,ok.1.1,ok.1.2,ok.2⟩

theorem read_clear {x : String} {σ : Parser.Vars} (h : Parser.get x σ = none) :
    VEnv.get (D := Dialect c gas) (Parser.bindings cd V σ) x = V.get x := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
    obtain ⟨y,v⟩ := p
    rw [Parser.get] at h
    split at h
    · contradiction
    · rename_i hn
      simpa [VEnv.get,Parser.bindings,hn] using ih h

/-- Execution from actual guard output. The pinned address survives the
parser on every normal path. -/
theorem read_run (ok : readCheck fuel R = true)
    (hf : Parser.Routines R.pv.memory.transcriptMptr f)
    (hn : R.pv.numInstances = R.cfg.numInstances) (he : Solidity.Eligible R cd)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product) (hc : G1CodecLaws R.E.g1)
    (env : Env cd s) (addr : U256) (qe : Option U256) :
    let fields := checks R.plan.proofLayout R.cfg.numInstances
    (FieldWords cd fields ∧ ∃ W t,
      ExecStmts (Dialect c gas) f (entered R addr qe) s (R.slice .transcriptParser) W t .normal ∧
      Same s t (applyAll cd s.memory (expected R.vk R.plan R.pv)) ∧
      VEnv.get W "r" = some (word r) ∧ VEnv.get W "success" = some 1 ∧
      VEnv.get W "quotientEvaluator" =
        VEnv.get (D := Dialect c gas) (locals addr qe) "quotientEvaluator") ∨
    (¬ FieldWords cd fields ∧ Stopped f (entered R addr qe) s (R.slice .transcriptParser)) := by
  obtain ⟨ρ,h⟩ := read_ok ok
  have hx := Parser.execute_sound (V := locals addr qe) fuel hf env
    (h.complete.valid he holds hc) h.run
  unfold Parser.Executed at hx
  rw [read_bindings] at hx
  rcases hx with ⟨hw,t,ht,hs⟩ | ⟨hw,W,t,bs,ht,halt⟩
  · refine .inl ⟨(h.complete.clean hn).mp hw,_,t,ht,by rw [← h.rows]; exact hs,
      Parser.get_sound h.complete.2.1,?_,read_clear h.clear⟩
    have hi : FieldWords cd (Parser.publicPositions R.pv) := by
      rw [Parser.Clean,h.complete.2.2.2,Parser.field_append] at hw
      exact hw.2
    have hok := Parser.get_sound (c := c) (gas := gas) (cd := cd) (V := locals addr qe) h.complete.1
    simpa only [Parser.Atom.value,ite_eq_left hi] using hok
  · exact .inr ⟨fun h' => hw ((h.complete.clean hn).mpr h'),W,t,bs,ht,halt⟩

#assert_axioms read_bindings [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
