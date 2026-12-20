import Midfall.Compiler.Evaluator.Inputs

/-!
Arithmetic validation replays the actual constant-substituted helper
and interpreter syntax. A whole-program control certificate separately
ensures totality and permitted accesses for every other calldata frame.
Only the matching frame is required to carry canonical verifier values.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}

open Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR bytesAt)
open Midfall.Generator (PlannedQuotient)
open Vm.Execution (vkBase ySlot Live Covered checkResults inputFields windows resultSlot selectorSlot)
open Direct.Structured (Bindings Output folded)
variable {l : Vm.Plan} {B : Bindings} {O : Output} {m : Vm.Memory}
  {G : Type} {vk : VerifyingKey FrR G} {out : CertOut}
  {plan : PlannedQuotient} {ext : QuotientExternal} {es : Direct.Terms r}

open Vm.Execution (nativeRows specialize Addressed Cells simulate)

variable {gs : Vm.Rows} {ws : Cells}


def checkMath (fuel : Nat) (vk : VerifyingKey FrR G) (out : CertOut)
    (B : Bindings) (O : Output) (q : PlannedQuotient) : Bool :=
  let l := out.out.plan
  match Direct.compileGates vk.cs vk.cs.gates.toList with
  | some gs =>
    let rows := nativeRows B.input gs O
    match simulate fuel (compactModel out q) B q with
    | some ws =>
      decide (Addressed (Midfall.CheckedGenerator.Arithmetic.packetPlan vk l) B gs) && decide (Vm.Execution.Safe l B ws) &&
      decide (Covered l rows) && checkResults l rows ws
    | none => false
  | none => false

structure Arithmetic (fuel : Nat) (vk : VerifyingKey FrR G) (out : CertOut)
    (B : Bindings) (O : Output) (q : PlannedQuotient) (gs : Vm.Rows) (ws : Cells) : Prop where
  generated : Direct.compileGates vk.cs vk.cs.gates.toList = some gs
  simulated : simulate fuel (compactModel out q) B q = some ws
  inputs : Addressed (Midfall.CheckedGenerator.Arithmetic.packetPlan vk out.out.plan) B gs
  safe : Vm.Execution.Safe out.out.plan B ws
  covered : Covered out.out.plan (nativeRows B.input gs O)
  results : checkResults out.out.plan (nativeRows B.input gs O) ws = true

theorem checkMath_iff : checkMath n vk out B O plan = true ↔
    ∃ gs ws, Arithmetic n vk out B O plan gs ws := by
  constructor
  · intro ok
    simp only [checkMath] at ok
    split at ok
    · rename_i gs hg
      split at ok
      · rename_i ws hs
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        exact ⟨_,_,hg,hs,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩
      · contradiction
    · contradiction
  · rintro ⟨gs,ws,h⟩
    simp only [checkMath,h.generated,h.simulated,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨h.inputs,h.safe⟩,h.covered⟩,h.results⟩

theorem no_shadow (d : Ports) (a : Window) : Vm.Execution.Pow.nonshadow (entry d a) = true := by
  simp only [Vm.Execution.Pow.nonshadow,entry,guards,List.all_append,List.all_cons,
    List.all_nil,List.all_map]
  simp [guardMemory,guardSize,hydrate,guardZero,Function.comp_def,guardWord]

theorem available (d : Ports) (a : Window) (b : Body) (c : ExternalCalls) (g : ExternalGas) :
    Vm.Execution.Pow.Available (Vm.Execution.Pow.present b)
      [hoist (Dialect c g) (fallback d a b)] := by
  intro h
  apply Vm.Execution.Pow.available_of_present [] _ rfl
  rw [fallback, List.append_assoc, Vm.Execution.Pow.present_after (no_shadow d a)]
  exact Vm.Execution.Pow.present_append h _

theorem Executed.opened (h : Executed d a b s t) (c : ExternalCalls) (g : ExternalGas) :
    ExecStmts (Dialect c g) [hoist (Dialect c g) (fallback d a b)]
      Replay.actual s b Replay.actual t .normal := by
  have he := Lift.step (i := localOps d.output) (j := (Dialect c g).Builtin)
    (Supports.openEvm d.output c g) h
  rw [Lift.enters] at he
  exact he

theorem Arithmetic.effects (h : Arithmetic n vk out B O plan gs ws)
    (hs : Live out.out.plan B m s) (run : Executed d a (core out plan) s t) :
    Vm.Execution.Effects m s t ws := by
  have hc : ExternalCalls.none.Functional := fun _ _ _ _ h _ => h.elim
  have hg : ExternalGas.none.Functional := fun _ _ _ h _ => h.elim
  exact (Vm.Execution.run_all h.simulated hc hg rfl (hs.ready plan)
    (available d a (core out plan) _ _) (run.opened _ _)).2.2

theorem Arithmetic.delivers (h : Arithmetic n vk out B O plan gs ws)
    (hs : Live out.out.plan B m s) (run : Executed d a (core out plan) s t) :
    Vm.Execution.Delivered out.out.plan B m s t (specialize m (nativeRows B.input gs O)) :=
  Vm.Execution.deliver hs h.safe h.covered h.results (h.effects hs run)

def Native (vk : VerifyingKey FrR G) (B : Bindings) (m : Vm.Memory) :=
  Direct.native vk (B.input.args m) (B.input.values vk.cs m)

def Lagrange (vk : VerifyingKey FrR G) (B : Bindings) (m : Vm.Memory) :=
  lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m)

theorem Arithmetic.native (h : Arithmetic n vk out B O plan gs ws)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m) :
    Native vk B m = if O.good m then .ok (specialize m (nativeRows B.input gs O)).toArray
      else .error Direct.Structured.inverseFault :=
  Vm.Execution.native_result h.generated hc m tri

theorem Arithmetic.correct (h : Arithmetic n vk out B O plan gs ws)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es)
    (hs : Live out.out.plan B m s) (run : Executed d a (core out plan) s t) :
    Vm.Execution.Delivered out.out.plan B m s t es.toList := by
  rw [h.native hc tri] at hn
  split at hn
  · cases hn
    rw [List.toList_toArray]
    exact h.delivers hs run
  · cases hn

#assert_axioms checkMath_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_shadow [propext, Quot.sound] native []
#assert_axioms available [propext, Quot.sound] native []
#assert_axioms Executed.opened [propext, Quot.sound] native []
#assert_axioms Arithmetic.effects [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arithmetic.delivers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arithmetic.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arithmetic.correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator
