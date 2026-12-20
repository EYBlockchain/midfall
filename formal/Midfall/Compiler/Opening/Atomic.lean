import Midfall.Compiler.Opening.Expressions

/-! Exact normal and reverting witnesses for the PCS checker. A successful
symbolic run may record inversion guards. At run time failure of any one
of those guards must produce a real Yul halt with a revert. -/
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

structure Result where
  state : Machine
  guards : List Term

def plain (σ : Machine) : Result := ⟨σ, []⟩

def Result.thenDo (a b : Result) : Result := ⟨b.state, a.guards ++ b.guards⟩

def Clean (m : Memory) (gs : List Term) : Prop := ∀ a ∈ gs, a.eval m ≠ 0

theorem clean_append (m : Memory) (xs ys : List Term) :
    Clean m (xs ++ ys) ↔ Clean m xs ∧ Clean m ys := by
  simp only [Clean, List.forall_mem_append]

def bindLet (ctx : Context) (σ : Machine) (n : Nat) (x : String) (e : Expr) : Option Machine :=
  (expression ctx σ n e).map fun w => {σ with vars := (x,w) :: σ.vars}

def assign (ctx : Context) (σ : Machine) (n : Nat) (x : String) (e : Expr) : Option Machine := do
  let w ← expression ctx σ n e
  (update x w σ.vars).map fun xs => {σ with vars := xs}

def write (σ : Machine) (op : Opcode) : List Value → Option Machine
  | [dst,w] => do
    let p ← dst.concrete
    if op = .mstore then some {σ with heap := insert σ.heap p.toNat (.word w)} else none
  | [dst,src,len] => do
    let p ← dst.concrete
    let q ← src.concrete
    let v ← pointAt σ.heap q.toNat
    if op = .mcopy ∧ len.concrete = some 128 then
      some {σ with heap := insert σ.heap p.toNat (.point v)}
    else none
  | _ => none

def action (ctx : Context) (σ : Machine) (n : Nat)
    (op : Opcode) (args : List Expr) : Option Machine := do
  let vs ← arguments (expression ctx σ n) args
  write σ op vs

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {s t : EvmState} {h : Heap} {ctx : Context}
  {c : ExternalCalls} {gas : ExternalGas} {V : VEnv (Dialect c gas)}
  {funs : FunEnv (Dialect c gas)} {σ : Machine}
variable {τ : Machine} {n : Nat} {ρ : Result} {code : Code}

/-- On the normal path the final environment is exact. A failed inverse
can stop inside a nested block, in which case no local result is needed. -/
def Executed (ι : Inputs G) (s t : EvmState)
    (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (σ : Machine) (ρ : Result) (code : Code) : Prop :=
  (Clean ι.scalar ρ.guards ∧ ∃ u, Step (Dialect c gas) funs (bindings ι.scalar V σ.vars) t code
    (.sres (bindings ι.scalar V ρ.state.vars) u .normal) ∧ Ready ι s u ρ.state.heap) ∨
  (¬ Clean ι.scalar ρ.guards ∧ ∃ W u bs, Step (Dialect c gas) funs (bindings ι.scalar V σ.vars)
    t code (.sres W u .halt) ∧ u.halted = some (.revert,bs))

theorem plain_run {u : EvmState}
    (he : Step (Dialect c gas) funs (bindings ι.scalar V σ.vars) t code
      (.sres (bindings ι.scalar V τ.vars) u .normal))
    (hr : Ready ι s u τ.heap) : Executed ι s t funs V σ (plain τ) code :=
  .inl ⟨by simp [plain,Clean], u, he, hr⟩

theorem bindLet_sound {x : String} {e : Expr}
    (hc : ctx.Holds ι s) (hmod : VEnv.get V "r" = some modulus)
    (hr : Ready ι s t σ.heap) (he : bindLet ctx σ n x e = some τ) :
    Executed ι s t funs V σ (plain τ) (.stmt (.letDecl [x] (some e))) := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨_,hev,hready⟩ := expression_sound (funs := funs) hc hmod σ n hr hv
  exact plain_run (Step.letVal hev rfl) hready

theorem assign_sound {x : String} {e : Expr}
    (hc : ctx.Holds ι s) (hmod : VEnv.get V "r" = some modulus)
    (hr : Ready ι s t σ.heap) (he : assign ctx σ n x e = some τ) :
    Executed ι s t funs V σ (plain τ) (.stmt (.assign [x] e)) := by
  obtain ⟨v,hv,hrest⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hrest
  obtain ⟨_,hev,hready⟩ := expression_sound (funs := funs) hc hmod σ n hr hv
  have hset := Step.assignVal (vars := [x]) hev rfl
  rw [Vm.Execution.update_sound hy] at hset
  exact plain_run hset hready

theorem write_sound {u : EvmState} {op : Opcode} {args : List Expr} {vs : List Value}
    (ha : EvalArgs (Dialect c gas) funs (bindings ι.scalar V σ.vars) t args
      (.vals (vs.map (Value.eval ι.scalar)) u))
    (hr : Ready ι s u σ.heap) (he : write σ op vs = some τ) :
    Executed ι s t funs V σ (plain τ) (.stmt (.exprStmt (.builtin op args))) := by
  unfold write at he
  split at he
  · rename_i dst w
    obtain ⟨p,hp,hrest⟩ := Option.bind_eq_some_iff.mp he
    split at hrest
    · subst op
      cases hrest
      simp only [List.map_cons, List.map_nil, Value.concrete_eval hp] at ha
      exact plain_run (Step.exprStmt (Step.builtinOk ha rfl)) (hr.store p.toNat w)
    · contradiction
  · obtain ⟨p,hp,h1⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨q,hq,h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨v,hv,h3⟩ := Option.bind_eq_some_iff.mp h2
    split at h3
    · rename_i hcopy
      obtain ⟨rfl, hlen⟩ := hcopy
      cases h3
      simp only [List.map_cons, List.map_nil, Value.concrete_eval hp, Value.concrete_eval hq,
        Value.concrete_eval hlen] at ha
      exact plain_run (Step.exprStmt (Step.builtinOk ha rfl)) (hr.copy hv p.toNat)
    · contradiction
  · contradiction

theorem action_sound {op : Opcode} {args : List Expr}
    (hc : ctx.Holds ι s) (hmod : VEnv.get V "r" = some modulus)
    (hr : Ready ι s t σ.heap) (he : action ctx σ n op args = some τ) :
    Executed ι s t funs V σ (plain τ) (.stmt (.exprStmt (.builtin op args))) := by
  obtain ⟨_,hargs,hw⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,ha,hmid⟩ := args_sound (expression_sound (funs := funs) hc hmod σ n) hr hargs
  exact write_sound ha hmid hw

#assert_axioms action_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms assign_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms bindLet_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
