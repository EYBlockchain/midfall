import Midfall.Compiler.Optimized.Certificate

/-! The lexical helper declarations are scoped inside the replacement
block. The outer call environment is therefore exactly the one validated
by the common entry, parser, opening and final pairing proofs. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Midfall.Yul.Bridge (Obs WorldEq)
open Solidity (Bundle Released scope viewOf At Exact Rejects fresh)
open Release (Artifact BackendLaws)
open Direct (Build heap word)
open Direct.Structured (guardText guardBody)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {fuel : Nat} {b : Bundle} {a : Artifact}
  {o : Direct.Product} {fs : Block} {d : Build} {gen : Emit.Generated} {opts : Options}
  {product : PairingProduct} {gas : ExternalGas} {cd : Bytes}


open Solidity (top Bounds Run Invoke invalid finish front_guard run_parsed dispatch_method fused body_cut)
variable {c : ExternalCalls} {C : Solidity.Context} {obs : Obs}

theorem Verified.scope_eq (v : Verified fuel gi opts a o fs gen) (addr : U256) :
    top c gas (assembly gi a.bundle o.build gen.body addr) = scope c gas gi a.bundle.base addr := by
  rw [← Bundle.stamped_scope]
  unfold assembly Bundle.stampedProgram
  rw [Middle.next_eq]
  simp only [next,middle,Middle.body,Bundle.quotientBlock,Bundle.numeratorBlock,guardedCode,
    top,hoist,List.filterMap_append]
  rw [v.direct]
  rfl

theorem Verified.invoke (v : Verified fuel gi opts a o fs gen)
    (hm : Runtime.Method cd) (h0 : C.world.callvalue = 0) (hc : c.Functional) (hg : gas.Functional) :
    Run c gas a.files.1 C cd obs ↔
      if Bounds cd then ∃ o',
        At (scope c gas gi a.bundle.base C.authorized) (fresh C.world cd) []
          (fresh C.world cd) (assembly gi a.bundle o.build gen.body C.authorized) o' ∧ obs = finish o'
      else obs = invalid (fresh C.world cd) := by
  obtain ⟨p,hp,hpin,hf,_,he⟩ := v.emitted
  have hi := front_guard v.checked.source.entry (v := p) hf hpin.2.2.2.2.1
  rw [run_parsed hp, Invoke, h0, dispatch_method hm]
  by_cases hd : Bounds cd
  · simp only [ite_eq_left hd, fused _ hi _ _ hc hg, he, body_cut, v.scope_eq]
  · simp only [ite_eq_right hd]

#assert_axioms Verified.scope_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.invoke [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

