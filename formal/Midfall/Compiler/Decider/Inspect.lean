import Midfall.Compiler.Decider.Program
import Midfall.Compiler.Decider.Routines
import Midfall.Compiler.Scope.Lookup

/-! Grammar, constant binding and memory checks on the actual source files. -/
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
variable [DecidableEq G₂]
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
open YulSemantics.SyntaxEq (stmtsBeq stmtsBeq_eq)
open Source (Verifier)
open Solidity (front mainBlock)
variable {v : Verifier} {addr : U256} {qe : Option U256}

/-- The grammar and execution uses exactly the source whose key runtime
was checked against the compiled payload. -/
structure KeyChecked (src : Bytes) (key : Halo2VerifyingKey) : Prop where
  runtime : Source.Key.check src key = true
  syntaxOK : ∃ k ts, Source.key src = some k ∧
    Scope.Grammar.Spelled src (Scope.Grammar.key k) ts ∧ Scope.Resolved [] [] k k

theorem key_ok {key : Halo2VerifyingKey} (h : Source.Key.check src key = true)
    (hk : Scope.keyCheck src = true) : KeyChecked src key := by
  unfold Scope.keyCheck at hk
  split at hk
  · rename_i k ts hp ht
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hk
    exact ⟨h,k,ts,hp,⟨Parity.lex_iff.mp ht,hk.1.2,hk.2⟩,Scope.checkRegion_sound hk.1.1⟩
  · contradiction

def memoryCheck (fuel : Nat) (runtime : Bytes) (p : Shell.Pin) (v : Verifier) : Bool :=
  let names := if p.isSome then Evaluator.splitVars else [("vk",.key)]
  Evaluator.checkAt fuel runtime names v.smoke (front v) (mainBlock v)

def Safe (runtime : Bytes) (p : Shell.Pin) (v : Verifier) : Prop :=
  match p with
  | none => Permissions.SafeBlocks runtime v
  | some _ => Evaluator.SafeBlocks runtime v.smoke (front v) (mainBlock v)

theorem safe {p : Shell.Pin} (ok : memoryCheck fuel src p v = true) : Safe src p v := by
  cases p with
  | none => exact Evaluator.checkInline_sound ok
  | some _ => exact Evaluator.checkBlocks_sound ok

def inspect (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant)
    (files : Files) : Bool :=
  let k := b.base.output.out.plan.vk
  Source.Key.check files.key k && Scope.keyCheck files.key &&
  Shell.check z.pin files.verifier &&
    match Shell.verifier z.pin files.verifier with
    | none => false
    | some v =>
      link gi b z v && memoryCheck fuel k.runtimeBytes z.pin v &&
        routineCheck gi b (mainBlock v) &&
        match z with
        | .literal => powerCheck b.base (mainBlock v)
        | _ => true

structure Inspected (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant)
    (files : Files) (v : Verifier) : Prop extends Linked gi b z v where
  keySource : KeyChecked files.key b.base.output.out.plan.vk
  shell : Shell.Checked z.pin files.verifier v
  permissions : Safe b.base.output.out.plan.vk.runtimeBytes z.pin v
  routines : routineCheck gi b (mainBlock v) = true
  power : z = .literal → powerCheck b.base (mainBlock v) = true
  accepted : inspect fuel gi b z files = true

variable {files : Files}

omit [DecidableEq G₂] in
theorem inspected (h : inspect fuel gi b z files = true) :
    ∃ v, Inspected fuel gi b z files v := by
  have hx := h
  simp only [inspect,Bool.and_eq_true] at hx
  obtain ⟨⟨⟨hk,hs⟩,hsh⟩,hx⟩ := hx
  obtain ⟨v,hv⟩ := Shell.checked hsh
  rw [hv.parsed] at hx
  simp only [Bool.and_eq_true] at hx
  obtain ⟨⟨⟨hl,hm⟩,hr⟩,hp⟩ := hx
  refine ⟨v,linked hl,key_ok hk hs,hv,safe hm,hr,?_,h⟩
  rintro rfl
  exact hp

#assert_axioms key_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms inspected [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
