import Midfall.Compiler.Transcript.Invoke

/-! A successful analysis constructs an execution. Every failing scalar guard
must produce a real revert. A checker refusal is a different outcome. -/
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

structure Result where
  vars : Vars
  effects : List Effect
  deriving Repr

def plain (σ : Vars) : Result := ⟨σ,[]⟩
def Result.follow (x y : Result) : Result := ⟨y.vars,x.effects ++ y.effects⟩

def declare (tm : Nat) (σ : Vars) (fuel : Nat) (x : String) (e : Expr) : Option Result := do
  let v ← rhs tm σ fuel e
  pure ⟨(x,v.1) :: σ,v.2⟩

def assign (tm : Nat) (σ : Vars) (fuel : Nat) (x : String) (e : Expr) : Option Result := do
  let v ← rhs tm σ fuel e
  let τ ← put x v.1 σ
  pure ⟨τ,v.2⟩

def action (op : Opcode) : List Val → Option Effect
  | [.atom (.lit dst),v] => if op = .mstore then some (.store dst.toNat v) else none
  | [.atom (.lit dst),.atom (.lit p),.atom (.lit n)] =>
    if op = .calldatacopy ∧ n = word 128 then some (.copy dst.toNat p.toNat) else none
  | _ => none

def perform (σ : Vars) (fuel : Nat) (op : Opcode) (es : List Expr) : Option Result := do
  let vs ← args (eval σ fuel) es
  let ef ← action op vs
  pure ⟨σ,[ef]⟩

def badScalar : Block := [.exprStmt (.call "fail" [num scalarErr])]

def guardAt (σ : Vars) (body : Block) : Val → Option Result
  | .atom (.flag ps) =>
    if YulSemantics.SyntaxEq.stmtsBeq body badScalar then some ⟨σ,[.check ps]⟩ else none
  | .atom (.lit w) => if w ≠ 0 then some (plain σ) else none
  | _ => none

def guardStep (σ : Vars) (fuel : Nat) (e : Expr) (body : Block) : Option Result := do
  let v ← eval σ fuel e
  guardAt σ body v

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}

variable {ρ : Result} {e : Expr} {fuel : Nat} {op : Opcode} {code : Code}

def Executed (cd : Bytes) (s : EvmState) (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (σ : Vars) (ρ : Result) (code : Code) : Prop :=
  (Clean cd ρ.effects ∧ ∃ t, Step (Dialect c gas) funs (bindings cd V σ) s code
    (.sres (bindings cd V ρ.vars) t .normal) ∧ Same s t (applyAll cd s.memory ρ.effects)) ∨
  (¬ Clean cd ρ.effects ∧ ∃ W t bs, Step (Dialect c gas) funs (bindings cd V σ) s code
    (.sres W t .halt) ∧ t.halted = some (.revert,bs))

theorem plain_ok (h : Step (Dialect c gas) funs (bindings cd V σ) s code
    (.sres (bindings cd V τ) t .normal)) (hs : Same s t s.memory) :
    Executed cd s funs V σ (plain τ) code :=
  .inl ⟨by simp [plain,Clean,guards,FieldWords],t,h,hs⟩

theorem declare_sound (hf : Routines tm funs) (env : Env cd s) (hv : Valid cd ρ.effects)
    (h : declare tm σ fuel x e = some ρ) :
    Executed cd s funs V σ ρ (.stmt (.letDecl [x] (some e))) := by
  obtain ⟨⟨a,xs⟩,ha,he⟩ := Option.bind_eq_some_iff.mp h
  cases he
  obtain ⟨t,ht,st,hc⟩ := rhs_sound (V := V) hf env hv ha
  exact .inl ⟨hc,t,Step.letVal ht rfl,st⟩

theorem assign_sound (hf : Routines tm funs) (env : Env cd s) (hv : Valid cd ρ.effects)
    (h : assign tm σ fuel x e = some ρ) :
    Executed cd s funs V σ ρ (.stmt (.assign [x] e)) := by
  obtain ⟨⟨a,xs⟩,ha,hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨τ,hw,he⟩ := Option.bind_eq_some_iff.mp hr
  cases he
  obtain ⟨t,ht,st,hc⟩ := rhs_sound (V := V) hf env hv ha
  have hs := Step.assignVal (vars := [x]) ht rfl
  rw [put_sound (a := a) hw] at hs
  exact .inl ⟨hc,t,hs,st⟩

theorem action_sound {vs : List Val} {ef : Effect} (env : Env cd s)
    (h : action op vs = some ef) :
    ∃ t, (Dialect c gas).Builtin op (vs.map (Val.value cd s.memory)) s (.ok [] t) ∧
      Same s t (write cd s.memory ef) ∧ Clean cd [ef] := by
  unfold action at h
  split at h
  · split at h
    · subst op
      cases h
      exact ⟨_,rfl,rfl,by simp [Clean,guards,FieldWords]⟩
    contradiction
  · split at h
    · rename_i hi
      obtain ⟨rfl,rfl⟩ := hi
      cases h
      exact ⟨_,rfl,copy_ok env _ _,by simp [Clean,guards,FieldWords]⟩
    contradiction
  contradiction

theorem perform_sound (env : Env cd s) (h : perform σ fuel op es = some ρ) :
    Executed cd s funs V σ ρ (.stmt (.exprStmt (.builtin op es))) := by
  obtain ⟨vs,hv,hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ef,ha,he⟩ := Option.bind_eq_some_iff.mp hr
  cases he
  obtain ⟨t,ht,st⟩ := args_sound (eval_sound (funs := funs) (V := V) fuel) env hv
  obtain ⟨u,hu,tu,hc⟩ := action_sound (c := c) (gas := gas) (env.next st) ha
  rw [st.memory] at hu tu
  exact .inl ⟨hc,u,Step.exprStmt (Step.builtinOk ht hu),st.trans tu⟩

#assert_axioms declare_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms assign_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms action_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms perform_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
