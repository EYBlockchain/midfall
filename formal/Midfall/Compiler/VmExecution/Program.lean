import Midfall.Compiler.VmExecution.Segments
import Midfall.Compiler.Slices
import Midfall.Compiler.Budget

/-!
Executable checker for the final constant-substituted QVM slice. Both
signature and body of each used helper are checked. The layout comparison
and symbolic execution are additional, independent checks on the artifact
whose key, packets and schedule have already passed `Vm.validate`.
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

def program (out : CertOut) : Block :=
  Solidity.closed (.qvm out) (Solidity.numerator (.qvm out))

def usePow (out : CertOut) : Bool := Pow.present (program out)

/-- The caller environment is derived from the single-proof profile,
    which has no accumulator. Constants are inlined in each slice. -/
def prefixSafe (out : CertOut) : Bool :=
  let pv := planViewOf out.out.plan out.out.model none
  let close := Solidity.closed (.qvm out)
  Pow.nonshadow (close (abiGuardBlock out.out.model)) &&
    Pow.nonshadow (close (Direct.before pv))

/-- Recursion into the interpreter loop consumes one unit per opcode. The
number of encoded bytes bounds that count, including one-byte operations.
The selector power loop and the actual syntax of generated callback bodies
contribute separately. The caller's remaining budget bounds expressions. -/
def allowance (fuel : Nat) (out : CertOut) (q : PlannedQuotient) : Nat :=
  fuel + q.program.len + q.program.selectorMaxPower + out.out.plan.sortedSimple.length +
    4 * Coverage.Syntax.Budget.count 64 (program out)

def simulate (fuel : Nat) (out : CertOut) (B : Bindings) (q : PlannedQuotient) : Option Cells :=
  let l := out.out.plan
  run (usePow out) (allowance fuel out q) (inputFields l B) (windows l q) (program out)

def check {G : Type} (fuel : Nat) (vk : VerifyingKey FrR G) (out : CertOut)
    (B : Bindings) (O : Output) : Bool :=
  let l := out.out.plan
  match l.quotient, Direct.compileGates vk.cs vk.cs.gates.toList with
  | some q, some gs =>
    let xs := nativeRows B.input gs O
    match simulate fuel out B q with
    | some ws =>
      prefixSafe out &&
      decide (Addressed (Arithmetic.packetPlan vk l) B gs) &&
      decide (Safe l B ws) &&
      decide (Covered l xs) &&
      checkResults l xs ws
    | none => false
  | _, _ => false

structure Verified {G : Type} (fuel : Nat) (vk : VerifyingKey FrR G) (out : CertOut)
    (B : Bindings) (O : Output) (q : PlannedQuotient) (gs : Rows) (κ α : Nat) (ws : Cells) : Prop
    extends Vm.Certificate vk (Arithmetic.packetPlan vk out.out.plan) q gs κ α where
  simulation : simulate fuel out B q = some ws
  prefixOk : prefixSafe out = true
  inputs : Addressed (Arithmetic.packetPlan vk out.out.plan) B gs
  safe : Safe out.out.plan B ws
  covered : Covered out.out.plan (nativeRows B.input gs O)
  results : checkResults out.out.plan (nativeRows B.input gs O) ws = true

variable {G : Type} {fuel : Nat} {vk : VerifyingKey FrR G} {out : CertOut}
  {B : Bindings} {O : Output} {q : PlannedQuotient} {gs : Rows} {κ α : Nat} {ws : Cells}

theorem check_iff :
    Vm.validate vk (Arithmetic.packetPlan vk out.out.plan) = true ∧ check fuel vk out B O = true ↔
      ∃ q gs κ α ws, Verified fuel vk out B O q gs κ α ws := by
  rw [Vm.validate_iff]
  constructor
  · rintro ⟨⟨q,gs,κ,α,hc⟩,ok⟩
    have hp : out.out.plan.quotient = some q := hc.plan
    simp only [check, hp, hc.generated] at ok
    split at ok
    · rename_i ws hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨hp₁,ha⟩,hs⟩,hcvg⟩,hout⟩ := ok
      exact ⟨q,gs,κ,α,ws,hc,hr,hp₁,ha,hs,hcvg,hout⟩
    · contradiction
  · rintro ⟨q,gs,κ,α,ws,v⟩
    refine ⟨⟨q,gs,κ,α,v.toCertificate⟩, ?_⟩
    have hp : out.out.plan.quotient = some q := v.plan
    simp only [check, hp, v.generated, v.simulation, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨v.prefixOk,v.inputs⟩,v.safe⟩,v.covered⟩,v.results⟩

variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState} {m : Memory}
  {funs : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}

theorem Verified.exec (v : Verified fuel vk out B O q gs κ α ws)
    (h : Live out.out.plan B m s) (mod : VEnv.get V "r" = some modulus)
    (pow : Pow.Available (usePow out) funs) :
    ∃ t, ExecStmts (Dialect c gas) funs V s (program out) V t .normal ∧
      Effects m s t ws ∧ Delivered out.out.plan B m s t (specialize m (nativeRows B.input gs O)) := by
  obtain ⟨t', he, eff⟩ := run_sound v.simulation funs V m s mod (h.ready q) pow
  exact ⟨t',he,eff,deliver h v.safe v.covered v.results eff⟩

theorem Verified.all (v : Verified fuel vk out B O q gs κ α ws)
    (hc : c.Functional) (hg : gas.Functional)
    (h : Live out.out.plan B m s) (mod : VEnv.get V "r" = some modulus)
    (pow : Pow.Available (usePow out) funs) {W : VEnv (Dialect c gas)} {o : YulSemantics.Outcome}
    (he : ExecStmts (Dialect c gas) funs V s (program out) W t o) :
    W = V ∧ o = .normal ∧ Effects m s t ws ∧
      Delivered out.out.plan B m s t (specialize m (nativeRows B.input gs O)) := by
  obtain ⟨rfl,rfl,eff⟩ := run_all v.simulation hc hg mod (h.ready q) pow he
  exact ⟨rfl,rfl,eff,deliver h v.safe v.covered v.results eff⟩

#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
