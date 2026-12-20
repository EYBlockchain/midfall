import Midfall.Compiler.Optimized.Check

/-! Bind optimized Direct to the same setup and byte-level frame as
the literal renderer. The table reads are the exact VK words required by
the existing setup. Nothing is assumed about old scratch contents. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Direct (Build Layout Gates Write heap word prime_internal)
open Direct.Structured (Bindings Output Supported Setup Changes modified one_change
  extend extend_eval start covered equivalent equivalent_sound rows Delivered Matches)
open Vm.Execution (nativeRows specialize horner)

variable {b : Build} {B : Bindings} {O : Output} {y : FrR} {m : Memory}
  {fuel : Nat} {body : Block} {s t : EvmState} {ws : Cells}
  {c : ExternalCalls} {gas : ExternalGas}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}


theorem consts_correct (h : Setup b B m y s) {p : Nat} {v : U256}
    (hm : (p,v) ∈ consts b) : heap s p = v := by
  obtain ⟨⟨w,i⟩,hi,he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
  simp only [List.getElem?_zipIdx,Nat.zero_add] at hj
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hj
  cases he
  exact h.constants _ _ hv

theorem initialized (h : Setup b B m y s) (ok : Supported b B O) :
    Changes (modified b) s ((primeWrite b).apply s) ∧
    Ready (extend m y y) ((primeWrite b).apply s) (context b B).fields (context b B).fixed := by
  have hp : (primeWrite b).dst < 2^256 := ok.layout.within (prime_internal _)
  have changes : Changes (modified b) s ((primeWrite b).apply s) :=
    one_change _ _ (.inl (prime_internal _)) hp
  have h' := h.preserved ok changes
  refine ⟨changes, ?_, ?_⟩
  · intro p x hx
    rcases List.mem_cons.mp hx with he | hm
    · cases he
      exact h'.challenge
    · obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
      cases he
      exact h'.inputs _ hq
  · intro p w hw
    rcases List.mem_cons.mp hw with he | hm
    · cases he
      exact (primeWrite b).stored s hp
    · exact consts_correct h' hm

theorem writes_frame (h : Effects m s t ws) (hw : Allowed b ws) :
    Changes (modified b) s t := by
  refine ⟨h.state.trans ?_, ?_, ?_⟩
  · exact congrArg (fun a => {s with memory := a, activeWords := t.activeWords}) h.memory.symm
  · intro i hi
    exact h.frameByte fun p x hp => hi p (hw (p,x) hp)
  · intro q hq
    exact h.frame fun p x hp => (hq p (hw (p,x) hp)).symm

theorem simulate_sound (h : Setup b B m y s) (ok : Supported b B O)
    (hr : simulate fuel b B body = some ws) (hw : Allowed b ws)
    (outer : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) :
    ∃ t, ExecStmts (Dialect c gas) outer V s (program b body) V t .normal ∧
      Changes (modified b) s t ∧ Effects (extend m y y) ((primeWrite b).apply s) t ws := by
  obtain ⟨changes,ready⟩ := initialized h ok
  unfold simulate at hr
  split at hr
  · rename_i out he
    cases hr
    obtain ⟨t,ht,eff⟩ := run_sound (ctx := context b B) (outer := outer) ready fuel
      (V := V) (σ := ⟨[],[]⟩) (Effects.initial _ _) he
    exact ⟨t, Step.seqCons ((primeWrite b).exec outer V s) (Step.seqCons ht Step.seqNil),
      changes.trans (writes_frame eff hw), eff⟩
  · contradiction

#assert_axioms initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms writes_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms simulate_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

