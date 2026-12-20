import Midfall.Compiler.VmExecution.Scope

/-!
Certificate for the closed, unguarded QVM numerator on its success branch.
The same theorem supplies the runtime-bytecode interpreter's reference
fold, the native verifier rows, and the actual Yul memory observations.
The guard for the native inversion fault is composed in `Guarded`.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV2 Midfall.Generator.Certified

open Direct.Structured (bindings_widths)

structure Agreement (l : Plan) (B : Bindings) (m : Memory) (s t : EvmState)
    (q : PlannedQuotient) (gs : Rows) (es : Direct.Terms r) : Prop
    extends Delivered l B m s t es.toList where
  order : es.toList.map Prod.fst = targets l gs
  accumulator : loadWord t.memory (mainSlot l) =
    frWord (Fold.vmBucket (m 0 (ySlot l)).val es.toList none)
  selector : ∀ ct ∈ tails q, loadWord t.memory (selectorSlot l ct.1) =
    frWord (Fold.selector ct.1 (m 0 (ySlot l)).val ct.2 es.toList
      q.plan.selectorFold.gapsByIdentity 0)

variable {fuel : Nat} {B : Bindings} {O : Output}
  {q : PlannedQuotient} {gs : Rows} {κ α : Nat} {ws : Cells}
  {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState} {m : Memory}

section General

variable {G : Type} {vk : VerifyingKey FrR G} {out : CertOut} {delta : FrR}

theorem Verified.native (v : Verified fuel vk out B O q gs κ α ws)
    (hc : Direct.Structured.compile vk B.input = .ok O)
    (tri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) =
      .ok (B.input.lagrange m)) :
    Direct.native vk (B.input.args m) (B.input.values vk.cs m) =
      if O.good m then .ok (specialize m (nativeRows B.input gs O)).toArray
      else .error Direct.Structured.inverseFault :=
  native_result v.generated hc m tri

theorem Verified.agreement (v : Verified fuel vk out B O q gs κ α ws)
    (hb : Direct.Structured.bindings vk delta out.out.plan = some B) {es : Direct.Terms r}
    (hn : Direct.native vk (B.input.args m) (B.input.values vk.cs m) = .ok es)
    (delivered : Delivered out.out.plan B m s t es.toList) :
    Agreement out.out.plan B m s t q gs es := by
  have hw := bindings_widths hb m
  have order := Vm.native_order v.generated v.sizes hw (B.input.readAt m) hn
  have fold := Vm.native_fold v.generated v.sizes v.ordered hw (B.input.readAt m) hn
    (m 0 (ySlot out.out.plan))
  refine ⟨delivered,order,?_,?_⟩
  · rw [fold.1]
    exact delivered.main
  · intro ct hct
    rw [fold.2 ct hct]
    have columns := ((schedule_iff _ _ _).mp v.ordered).1.2.1
    apply delivered.selectors
    change ct.1 ∈ (Arithmetic.packetPlan vk out.out.plan).sortedSimple
    rw [← columns, ← all_columns v.ordered]
    exact List.mem_map.mpr ⟨ct,hct,rfl⟩

end General

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {mode : Solidity.Mode} {out : CertOut}

/-- Instantiate every premise about code by the artifact checks and the
    parsed source. The remaining state premises describe the inputs of the
    quotient phase. No execution or output value is postulated. -/
theorem connected (cert : Solidity.Certified gi mode (.qvm out))
    (ok : check fuel gi.vk out B O = true)
    (hb : Direct.Structured.bindings gi.vk gi.E.delta out.out.plan = some B)
    (hc : Direct.Structured.compile gi.vk B.input = .ok O)
    (h : Live out.out.plan B m s)
    (tri : lagrangeTriple gi.vk (B.input.x.eval m) (B.input.xn.eval m) =
      .ok (B.input.lagrange m)) (good : O.good m)
    (addr : U256) (V : VEnv (Dialect c gas)) (mod : VEnv.get V "r" = some modulus) :
    ∃ q gs κ α ws es t, Verified fuel gi.vk out B O q gs κ α ws ∧
      Direct.native gi.vk (B.input.args m) (B.input.values gi.vk.cs m) = .ok es ∧
      ExecStmts (Dialect c gas) (Solidity.scope c gas gi (.qvm out) addr)
        V s (program out) V t .normal ∧
      Effects m s t ws ∧ Agreement out.out.plan B m s t q gs es := by
  obtain ⟨q,gs,κ,α,ws,v⟩ := check_iff.mp ⟨validated cert,ok⟩
  have hn := v.native hc tri
  rw [ite_eq_left good] at hn
  obtain ⟨t,exec,eff,delivered⟩ := v.exec h mod (scope_available cert v.prefixOk addr c gas)
  refine ⟨q,gs,κ,α,ws,_,t,v,hn,exec,eff,v.agreement hb hn ?_⟩
  simpa only [List.toList_toArray] using delivered

theorem correct (cert : Solidity.Certified gi mode (.qvm out))
    (ok : check fuel gi.vk out B O = true)
    (hb : Direct.Structured.bindings gi.vk gi.E.delta out.out.plan = some B)
    (hc : Direct.Structured.compile gi.vk B.input = .ok O)
    (h : Live out.out.plan B m s)
    (tri : lagrangeTriple gi.vk (B.input.x.eval m) (B.input.xn.eval m) =
      .ok (B.input.lagrange m)) (good : O.good m)
    (addr : U256) (V : VEnv (Dialect c gas)) (mod : VEnv.get V "r" = some modulus) :
    ∃ es t, Direct.native gi.vk (B.input.args m) (B.input.values gi.vk.cs m) = .ok es ∧
      ExecStmts (Dialect c gas) (Solidity.scope c gas gi (.qvm out) addr) V s
        (Solidity.closed (.qvm out) (Solidity.numerator (.qvm out))) V t .normal ∧
      Delivered out.out.plan B m s t es.toList := by
  obtain ⟨_,_,_,_,_,es,t,_,hn,he,_,ha⟩ := connected cert ok hb hc h tri good addr V mod
  exact ⟨es,t,hn,he,ha.toDelivered⟩

#assert_axioms Verified.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.agreement [propext, Classical.choice, Quot.sound] native []
#assert_axioms connected [propext, Classical.choice, Quot.sound] native []
#assert_axioms correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
