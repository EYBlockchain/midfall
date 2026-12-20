import Midfall.Compiler.Optimized.Run
import Midfall.Compiler.DirectFamilies.Execution
import Midfall.Compiler.VmExecution.Native

/-! Check an optimized Direct schedule against the native verifier.
Each bucket is compared to a Horner fold across the full native row
stream. Every write is bounded, including dead stores and helper scratch.
Only the leading modulus store is noncanonical, so it is kept separate. -/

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


def primeWrite (b : Build) : Write := ⟨b.layout.prime, .lit (word r)⟩

def program (b : Build) (body : Block) : Block :=
  [(primeWrite b).emit, .block body]

def consts (b : Build) : Constants :=
  (Direct.table b.gs).zipIdx.map fun (w,i) => (b.layout.constPtr i, w.value)

def context (b : Build) (B : Bindings) : Context :=
  ⟨(b.yp,start) :: B.fields, (b.layout.prime,modulus) :: consts b⟩

def simulate (fuel : Nat) (b : Build) (B : Bindings) (body : Block) : Option Cells :=
  match run (context b B) fuel [] ⟨[],[]⟩ (.stmt (.block body)) with
  | some ⟨[],ws⟩ => some ws
  | _ => none

def checkedSlot (ws : Cells) (p : Nat) (t : Term) : Bool :=
  match ws.lookup p with
  | some u => equivalent u t
  | none => false

def matchesAt (b : Build) (B : Bindings) (O : Output) (ws : Cells) : Bool :=
  let target := fun i => horner i start (nativeRows B.input b.gs O)
  checkedSlot ws b.dest (.neg (target none)) &&
  b.layout.buckets.all (fun i => checkedSlot ws (b.layout.bucket i) (target i))

def Allowed (b : Build) (ws : Cells) : Prop :=
  ∀ p ∈ ws, modified b p.1

instance (b : Build) (ws : Cells) : Decidable (Allowed b ws) := by
  unfold Allowed modified Layout.internal
  infer_instance

def covers (b : Build) (B : Bindings) (O : Output) : Bool :=
  (nativeRows B.input b.gs O).all (fun row => covered B row.2)

def verify (fuel : Nat) (b : Build) (B : Bindings) (O : Output) (body : Block) : Bool :=
  decide (Supported b B O) && covers b B O &&
    match simulate fuel b B body with
    | some ws => decide (Allowed b ws) && matchesAt b B O ws
    | none => false

structure Certificate (fuel : Nat) (b : Build) (B : Bindings) (O : Output)
    (body : Block) (ws : Cells) : Prop where
  supported : Supported b B O
  covered : covers b B O = true
  executes : simulate fuel b B body = some ws
  writes : Allowed b ws
  agrees : matchesAt b B O ws = true

variable {b : Build} {B : Bindings} {O : Output} {y : FrR} {m : Memory}
  {fuel : Nat} {body : Block} {s t : EvmState} {ws : Cells}
  {c : ExternalCalls} {gas : ExternalGas}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}


theorem verify_iff : verify fuel b B O body = true ↔
    ∃ ws, Certificate fuel b B O body ws := by
  constructor
  · intro h
    obtain ⟨hleft,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp hleft
    cases he : simulate fuel b B body with
    | none => rw [he] at hr; contradiction
    | some ws =>
      rw [he] at hr
      obtain ⟨hw,hm⟩ := Bool.and_eq_true_iff.mp hr
      exact ⟨ws, of_decide_eq_true hs, hc, he, of_decide_eq_true hw, hm⟩
  · rintro ⟨ws, hc⟩
    simp only [verify, hc.executes, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hc.supported,hc.covered⟩,hc.writes,hc.agrees⟩

#assert_axioms verify_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

