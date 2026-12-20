import Midfall.Compiler.Transcript.Control

/-! An accepted translation covers the raw points and all scalar positions.
The deferred public-input guard is checked a second time by the generated tail. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

def publicPositions (pv : PlanView) := instanceOffsets (pv.proofLayout.proofEnd+32) pv.numInstances

def complete (pv : PlanView) (ρ : Result) : Prop :=
  get "success" ρ.vars = some (.flag (publicPositions pv)) ∧
  get "r" ρ.vars = some (.lit (word r)) ∧
  points ρ.effects = PointCheck.offsets pv ∧
  guards ρ.effects = checks pv.proofLayout pv.numInstances ++ publicPositions pv

instance (pv : PlanView) (ρ : Result) : Decidable (complete pv ρ) := by
  unfold complete; infer_instance

def translate (fuel : Nat) (pv : PlanView) (fs body : Block) : Option (List Effect) := do
  let tm := pv.memory.transcriptMptr
  guard (helperCheck tm fs)
  let ρ ← execute tm fuel initial (.stmts body)
  guard (complete pv ρ)
  pure ρ.effects

theorem translated {fuel : Nat} {pv : PlanView} {fs body : Block} {xs : List Effect}
    (h : translate fuel pv fs body = some xs) :
    helperCheck pv.memory.transcriptMptr fs = true ∧
    ∃ ρ, execute pv.memory.transcriptMptr fuel initial (.stmts body) = some ρ ∧
      complete pv ρ ∧ ρ.effects = xs := by
  unfold translate at h
  simp only [guard] at h
  split at h
  · rename_i hf
    obtain ⟨_,_,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ρ,he,hr'⟩ := Option.bind_eq_some_iff.mp hr
    split at hr'
    · rename_i hc
      cases hr'
      exact ⟨hf,ρ,he,hc,rfl⟩
    contradiction
  contradiction

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
  {b : Bundle} {cd : Bytes} {ms : List (Msg FrR G₁)} {iw : Array Word256} {inst : Array FrR}
variable {c : ExternalCalls} {gas : ExternalGas} {s : EvmState} {xs : List Effect}
  {ρ : Result} {c₂ : G2Enc G₂} {product : Midfall.Yul.PairingProduct}

theorem complete.valid (h : complete R.pv ρ) (he : Eligible R cd)
    (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product) (hc : G1CodecLaws R.E.g1) :
    Valid cd ρ.effects := by
  intro p hp
  rw [h.2.2.1] at hp
  exact (good_word (R := R) holds hc (he.2 p hp)).1

theorem complete.clean (h : complete R.pv ρ) (hn : R.pv.numInstances = R.cfg.numInstances) :
    Clean cd ρ.effects ↔ FieldWords cd (checks R.plan.proofLayout R.cfg.numInstances) := by
  rw [Clean,h.2.2.2,field_append,← hn]
  exact ⟨And.left,fun a => ⟨a,(field_append.mp a).1⟩⟩

theorem run {fuel : Nat} (hp : PfxFacts R) (hn : R.pv.numInstances = R.cfg.numInstances) (he : Eligible R cd)
    (holds : Eip2537.Holds (P := P) R.E.g1 c₂ product) (hc : G1CodecLaws R.E.g1)
    (env : Env cd s) (addr : U256) (rest : Block)
    (h : translate fuel R.pv R.helpers (R.slice .transcriptParser) = some xs) :
    let f := Solidity.top c gas (R.preBlock addr ++ rest)
    let p := checks R.plan.proofLayout R.cfg.numInstances
    (FieldWords cd p ∧ ∃ W t,
      ExecStmts (Dialect c gas) f (startLocals addr) s (R.slice .transcriptParser) W t .normal ∧
      Same s t (applyAll cd s.memory xs) ∧ VEnv.get W "r" = some (word r) ∧
      VEnv.get W "success" = some 1) ∨
    (¬ FieldWords cd p ∧ ∃ W t bs,
      ExecStmts (Dialect c gas) f (startLocals addr) s (R.slice .transcriptParser) W t .halt ∧
        t.halted = some (.revert,bs)) := by
  obtain ⟨hh,ρ,ht,hd,rfl⟩ := translated h
  have hr := routines (c := c) (gas := gas) hp addr rest hh
  have hx := execute_sound (V := [("vk",addr)]) fuel hr env (hd.valid he holds hc) ht
  unfold Executed at hx
  rw [bindings_initial] at hx
  rcases hx with ⟨hw,t,ht,hs⟩ | ⟨hw,W,t,bs,ht,halt⟩
  · have hf := (hd.clean hn).mp hw
    refine .inl ⟨hf,_,t,ht,hs,get_sound hd.2.1,?_⟩
    have hi : FieldWords cd (publicPositions R.pv) := by
      rw [Clean,hd.2.2.2,field_append] at hw
      exact hw.2
    have hok := get_sound (c := c) (gas := gas) (cd := cd) (V := [("vk",addr)]) hd.1
    simpa only [Atom.value,ite_eq_left hi] using hok
  · exact .inr ⟨fun h => hw ((hd.clean hn).mpr h),W,t,bs,ht,halt⟩

#assert_axioms translated [propext, Classical.choice, Quot.sound] native []
#assert_axioms complete.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms complete.clean [propext, Classical.choice, Quot.sound] native []
#assert_axioms run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
