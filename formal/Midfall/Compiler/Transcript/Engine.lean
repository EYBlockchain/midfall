import Midfall.Compiler.Transcript.Guard
import Midfall.Compiler.Opening.Control

/-! Translate a closed parser into a sequence of effects, or refuse it.
The bound controls the translation, never the semantics of an accepted parser. -/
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

abbrev Engine := Vars → Code → Option Result

def Result.endScope (σ : Vars) (ρ : Result) : Result := ⟨pop σ ρ.vars,ρ.effects⟩

def block (go : Engine) (σ : Vars) (b : Block) : Option Result :=
  if Opening.localOnly b then (go σ (.stmts b)).map (Result.endScope σ) else none

def start (go : Engine) (σ : Vars) (init : Block) (e : Expr) (post body : Block) :
    Option Result :=
  if Opening.localOnly init then do
    let a ← go σ (.stmts init)
    let b ← go a.vars (.loop e post body)
    pure ((a.follow b).endScope σ)
  else none

def iteration (go : Engine) (σ : Vars) (fuel : Nat) (e : Expr) (post body : Block) :
    Option Result := do
  let w ← test σ fuel e
  if w = 0 then pure (plain σ)
  else
    let a ← go σ (.stmt (.block body))
    let b ← go a.vars (.stmt (.block post))
    let c ← go b.vars (.loop e post body)
    pure (a.follow (b.follow c))

def one (tm : Nat) (go : Engine) (σ : Vars) (fuel : Nat) : Stmt → Option Result
  | .block b => block go σ b
  | .letDecl [x] (some e) => declare tm σ fuel x e
  | .assign [x] e => assign tm σ fuel x e
  | .exprStmt (.builtin op es) => perform σ fuel op es
  | .cond (.builtin .iszero [e]) body => guardStep σ fuel e body
  | .forLoop init e post body => start go σ init e post body
  | _ => none

def step (tm : Nat) (go : Engine) (fuel : Nat) (σ : Vars) : Code → Option Result
  | .stmt a => one tm go σ fuel a
  | .stmts [] => some (plain σ)
  | .stmts (a :: rest) => do
    let b ← go σ (.stmt a)
    let d ← go b.vars (.stmts rest)
    pure (b.follow d)
  | .loop e post body => iteration go σ fuel e post body
  | _ => none

def execute (tm : Nat) : Nat → Engine
  | 0 => fun _ _ => none
  | fuel+1 => step tm (execute tm fuel) fuel

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}
variable {ρ : Result} {e : Expr} {fuel : Nat} {op : Opcode} {code : Code}
  {init body post : Block}
variable {go : Engine} {i j k : Result}

def EngineSound (tm : Nat) (cd : Bytes) (V : VEnv (Dialect c gas)) (go : Engine) : Prop :=
  ∀ {funs : FunEnv (Dialect c gas)} {s σ ρ code},
    Routines tm funs → Env cd s → Valid cd ρ.effects → go σ code = some ρ →
    Executed cd s funs V σ ρ code

theorem followed (a : Same s t (applyAll cd s.memory i.effects))
    (b : Same t u (applyAll cd t.memory j.effects)) :
    Same s u (applyAll cd s.memory (i.follow j).effects) := by
  rw [a.memory] at b
  rw [Result.follow,apply_append]
  exact a.trans b

theorem block_sound (good : EngineSound tm cd V go) (hf : Routines tm funs) (env : Env cd s)
    (hv : Valid cd ρ.effects) (h : block go σ body = some ρ) :
    Executed cd s funs V σ ρ (.stmt (.block body)) := by
  unfold block at h
  split at h
  · rename_i hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    rcases good (ρ := a) (hf.extend (Opening.localOnly_sound hb)) env hv ha with
      ⟨hc,t,ht,st⟩ | ⟨hc,W,t,bs,ht,hh⟩
    · have he := Step.block ht
      rw [pop_sound] at he
      exact .inl ⟨hc,t,he,st⟩
    · exact .inr ⟨hc,_,t,bs,Step.block ht,hh⟩
  contradiction

theorem start_sound (good : EngineSound tm cd V go) (hf : Routines tm funs) (env : Env cd s)
    (hv : Valid cd ρ.effects) (h : start go σ init e post body = some ρ) :
    Executed cd s funs V σ ρ (.stmt (.forLoop init e post body)) := by
  unfold start at h
  split at h
  · rename_i hi
    obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hr
    cases he
    have ff := hf.extend (Opening.localOnly_sound hi)
    obtain ⟨va,vb⟩ := (valid_append (xs := a.effects) (ys := b.effects)).mp hv
    rcases good ff env va ha with ⟨ca,t,ht,st⟩ | ⟨ca,W,t,bs,ht,hh⟩
    · rcases good ff (env.next st) vb hb with ⟨cb,u,hu,tu⟩ | ⟨cb,W,u,bs,hu,hh⟩
      · have hloop := Step.forLoop ht hu
        rw [pop_sound] at hloop
        exact .inl ⟨clean_append.mpr ⟨ca,cb⟩,u,hloop,followed st tu⟩
      · exact .inr ⟨fun h => cb (clean_append.mp h).2,_,u,bs,Step.forLoop ht hu,hh⟩
    · exact .inr ⟨fun h => ca (clean_append.mp h).1,_,t,bs,Step.forInitHalt ht,hh⟩
  contradiction

#assert_axioms followed [propext, Classical.choice, Quot.sound] native []
#assert_axioms block_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
