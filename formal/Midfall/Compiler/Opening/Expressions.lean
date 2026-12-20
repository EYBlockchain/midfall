import Midfall.Compiler.Opening.Memory

/-!
The PCS expression checker works on the parsed post-inlining block.
The only non-polynomial scalar operations are the low-128-bit mask and
scalar inversion. A finite table names each result as a field term.
`Context.Holds` checks their meaning independently of the code.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)

structure Context where
  calldata : List (Nat × Term)
  masks : List (Term × Term)
  inverses : List (Term × Term)
  scratch : Nat

structure Machine where
  vars : Locals
  heap : Heap

def mask : U256 := BitVec.ofNat 256 (2^128 - 1)

structure Context.Holds {G : Type} (ctx : Context) (ι : Inputs G) (s : EvmState) : Prop where
  calldata : ∀ p a, (p,a) ∈ ctx.calldata →
    wordFrom s.env.calldata p = frWord (a.eval ι.scalar)
  masks : ∀ a b, (a,b) ∈ ctx.masks →
    frWord (b.eval ι.scalar) = frWord (a.eval ι.scalar) &&& mask
  inverses : ∀ a b, (a,b) ∈ ctx.inverses → b.eval ι.scalar = (a.eval ι.scalar)⁻¹

def unary (ctx : Context) (h : Heap) (op : Opcode) (v : Value) : Option Value := do
  let p ← v.concrete
  if op = .mload then load h p.toNat
  else if op = .calldataload then (ctx.calldata.lookup p.toNat).map Value.field
  else none

def binary (ctx : Context) (op : Opcode) (x y : Value) : Option Value :=
  if op = .and ∧ y.concrete = some mask then do
    let a ← x.canonical
    let b ← ctx.masks.lookup a
    pure (.field b)
  else Vm.Execution.binary op x y

def operation (ctx : Context) (h : Heap) (op : Opcode) : List Value → Option Value
  | [x] => unary ctx h op x
  | [x,y] => binary ctx op x y
  | [x,y,z] => Vm.Execution.ternary op x y z
  | _ => none

def expression (ctx : Context) (σ : Machine) : Nat → Expr → Option Value
  | 0, _ => none
  | n+1, .builtin op args => do
    let vs ← arguments (expression ctx σ n) args
    operation ctx σ.heap op vs
  | _+1, .lit l => some (.lit (litValue l))
  | _+1, .var x => get x σ.vars
  | _+1, .call _ _ => none

def test (ctx : Context) (σ : Machine) (fuel : Nat) (e : Expr) : Option U256 := do
  let v ← expression ctx σ fuel e
  v.concrete

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {s t : EvmState} {h : Heap} {ctx : Context}
  {c : ExternalCalls} {gas : ExternalGas} {V : VEnv (Dialect c gas)}
  {funs : FunEnv (Dialect c gas)} {σ : Machine}

theorem lookup_pair {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {x : α} {y : β} (he : xs.lookup x = some y) : (x,y) ∈ xs := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp he
  simp

theorem unary_sound {op : Opcode} {v w : Value}
    (hc : ctx.Holds ι s) (hr : Ready ι s t h) (he : unary ctx h op v = some w) :
    ∃ t', (Dialect c gas).Builtin op [v.eval ι.scalar] t (.ok [w.eval ι.scalar] t') ∧
      Ready ι s t' h := by
  unfold unary at he
  obtain ⟨p,hp,hres⟩ := Option.bind_eq_some_iff.mp he
  rw [Value.concrete_eval hp]
  split at hres
  · subst op
    rw [← hr.load hres]
    exact ⟨_, rfl, hr.touch p.toNat⟩
  split at hres
  · subst op
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hres
    have hw : wordFrom t.env.calldata p.toNat = frWord (a.eval ι.scalar) := by
      rw [hr.env, hc.calldata _ _ (lookup_pair ha)]
    rw [Value.eval, ← hw]
    exact ⟨_, rfl, hr⟩
  contradiction

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem binary_sound {op : Opcode} {x y w : Value}
    (hc : ctx.Holds ι s) (he : binary ctx op x y = some w) :
    (Dialect c gas).Builtin op [x.eval ι.scalar, y.eval ι.scalar] t
      (.ok [w.eval ι.scalar] t) := by
  unfold binary at he
  split at he
  · rename_i hp
    obtain ⟨rfl, hm⟩ := hp
    obtain ⟨a,ha,hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨b,hb,hfield⟩ := Option.bind_eq_some_iff.mp hrest
    cases hfield
    rw [Value.eval, hc.masks _ _ (lookup_pair hb), Value.canonical_eval ha,
      Value.concrete_eval hm]
    rfl
  · exact Vm.Execution.binary_sound he

theorem operation_sound {op : Opcode} {vs : List Value} {w : Value}
    (hc : ctx.Holds ι s) (hr : Ready ι s t h) (he : operation ctx h op vs = some w) :
    ∃ t', (Dialect c gas).Builtin op (vs.map (Value.eval ι.scalar)) t
      (.ok [w.eval ι.scalar] t') ∧ Ready ι s t' h := by
  unfold operation at he
  split at he
  · exact unary_sound hc hr he
  · exact ⟨_, binary_sound hc he, hr⟩
  · exact ⟨_, Vm.Execution.ternary_sound he, hr⟩
  · contradiction

def ExprSound (ι : Inputs G) (s : EvmState) (funs : FunEnv (Dialect c gas))
    (V : VEnv (Dialect c gas)) (σ : Machine) (f : Expr → Option Value) : Prop :=
  ∀ {e v t}, Ready ι s t σ.heap → f e = some v →
    ∃ t', EvalExpr (Dialect c gas) funs (bindings ι.scalar V σ.vars) t e
      (.vals [v.eval ι.scalar] t') ∧ Ready ι s t' σ.heap

theorem args_sound {f : Expr → Option Value} (good : ExprSound ι s funs V σ f)
    {es : List Expr} {vs : List Value}
    (hr : Ready ι s t σ.heap) (he : arguments f es = some vs) :
    ∃ t', EvalArgs (Dialect c gas) funs (bindings ι.scalar V σ.vars) t es
      (.vals (vs.map (Value.eval ι.scalar)) t') ∧ Ready ι s t' σ.heap := by
  induction es generalizing vs with
  | nil =>
    cases he
    exact ⟨_, Step.argsNil, hr⟩
  | cons a es ih =>
    rw [arguments] at he
    obtain ⟨ws, hws, hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨v, hv, hout⟩ := Option.bind_eq_some_iff.mp hrest
    cases hout
    obtain ⟨_, hs, hmid⟩ := ih hws
    obtain ⟨_, ha, hend⟩ := good hmid hv
    exact ⟨_, Step.argsCons hs ha, hend⟩

theorem expression_sound (hc : ctx.Holds ι s) (hmod : VEnv.get V "r" = some modulus)
    (σ : Machine) (fuel : Nat) : ExprSound ι s funs V σ (expression ctx σ fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ he; contradiction
  | succ n ih =>
    intro e v t hr he
    cases e with
    | var x =>
      exact ⟨_, Step.var (Vm.Execution.get_sound hmod he), hr⟩
    | lit l =>
      cases he
      exact ⟨_, Step.lit, hr⟩
    | builtin op args =>
      rw [expression] at he
      obtain ⟨vs, hva, hop⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨_, ha, hmid⟩ := args_sound ih hr hva
      obtain ⟨_, hf, hend⟩ := operation_sound (c := c) (gas := gas) hc hmid hop
      exact ⟨_, Step.builtinOk ha hf, hend⟩
    | call _ _ => contradiction

theorem test_sound {fuel : Nat} {e : Expr} {w : U256}
    (hc : ctx.Holds ι s) (hmod : VEnv.get V "r" = some modulus)
    (hr : Ready ι s t σ.heap) (he : test ctx σ fuel e = some w) :
    ∃ t', EvalExpr (Dialect c gas) funs (bindings ι.scalar V σ.vars) t e
      (.vals [w] t') ∧ Ready ι s t' σ.heap := by
  unfold test at he
  obtain ⟨v,hv,hw⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_, heval, hend⟩ := expression_sound (funs := funs) hc hmod σ fuel hr hv
  rw [Value.concrete_eval hw] at heval
  exact ⟨_, heval, hend⟩

#assert_axioms expression_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
