import Midfall.Compiler.VmExecution.Atomic

/-!
Structured control flow in the closed numerator. Control must resolve
to a concrete EVM word. For a successful loop we derive each iteration
and a final false test. No invariant about a generated arm's arithmetic,
the schedule or the final values is supplied to the executor.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

abbrev Engine := Machine → Code → Option Machine

def popScope (σ τ : Machine) : Machine :=
  {τ with vars := restore σ.vars τ.vars}

def block (go : Engine) (σ : Machine) (b : Block) : Option Machine :=
  if Pow.nonshadow b then (go σ (.stmts b)).map (popScope σ) else none

def start (go : Engine) (σ : Machine) (init : Block) (e : Expr) (post body : Block) :
    Option Machine :=
  if Pow.nonshadow init then do
    let mid ← go σ (.stmts init)
    (go mid (.loop e post body)).map (popScope σ)
  else none

def conditional (ctx : Context) (go : Engine) (σ : Machine) (fuel : Nat)
    (e : Expr) (body : Block) : Option Machine := do
  let w ← testWord ctx σ fuel e
  if w = 0 then some σ else go σ (.stmt (.block body))

def dispatch (ctx : Context) (go : Engine) (σ : Machine) (fuel : Nat)
    (e : Expr) (cases : List (YulSemantics.Literal × Block)) (dflt : Option Block) :
    Option Machine := do
  let w ← testWord ctx σ fuel e
  go σ (.stmt (.block (YulSemantics.selectSwitch evm w cases dflt)))

def iteration (ctx : Context) (go : Engine) (σ : Machine) (fuel : Nat)
    (e : Expr) (post body : Block) : Option Machine := do
  let w ← testWord ctx σ fuel e
  if w = 0 then some σ
  else
    let mid ← go σ (.stmt (.block body))
    let next ← go mid (.stmt (.block post))
    go next (.loop e post body)

variable {c : ExternalCalls} {gas : ExternalGas}

def EngineSound (ctx : Context) (m : Memory) (s : EvmState) (V : VEnv (Dialect c gas))
    (go : Engine) : Prop :=
  ∀ {funs : FunEnv (Dialect c gas)} {σ τ t code}, Preconditions ctx m s funs V →
    Effects m s t σ.writes → go σ code = some τ → Executes m s t funs V σ τ code

variable {ctx : Context} {m : Memory} {s t : EvmState} {V : VEnv (Dialect c gas)}
  {go : Engine} {funs : FunEnv (Dialect c gas)} {σ τ : Machine}
  {fuel : Nat} {body init post : Block} {e : Expr}

theorem Preconditions.extend (pre : Preconditions ctx m s funs V)
    (ok : Pow.nonshadow body = true) :
    Preconditions ctx m s (YulSemantics.hoist (Dialect c gas) body :: funs) V :=
  ⟨pre.ready, pre.available.extend ok, pre.mod⟩

theorem block_sound (good : EngineSound ctx m s V go) (pre : Preconditions ctx m s funs V)
    (h : Effects m s t σ.writes) (hr : block go σ body = some τ) :
    Executes m s t funs V σ τ (.stmt (.block body)) := by
  unfold block at hr
  split at hr
  · rename_i hs
    obtain ⟨mid,hmid,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨t',he,h'⟩ := good (pre.extend hs) h hmid
    have hb := Step.block he
    rw [restore_sound] at hb
    exact ⟨t', hb, h'⟩
  · contradiction

theorem start_sound (good : EngineSound ctx m s V go) (pre : Preconditions ctx m s funs V)
    (h : Effects m s t σ.writes) (hr : start go σ init e post body = some τ) :
    Executes m s t funs V σ τ (.stmt (.forLoop init e post body)) := by
  unfold start at hr
  split at hr
  · rename_i hs
    obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨_,hi,h'⟩ := good (pre.extend hs) h ha
    obtain ⟨t',hl,h''⟩ := good (pre.extend hs) h' hb
    have hf := Step.forLoop hi hl
    rw [restore_sound] at hf
    exact ⟨t', hf, h''⟩
  · contradiction

theorem conditional_sound (good : EngineSound ctx m s V go) (pre : Preconditions ctx m s funs V)
    (h : Effects m s t σ.writes) (hr : conditional ctx go σ fuel e body = some τ) :
    Executes m s t funs V σ τ (.stmt (.cond e body)) := by
  unfold conditional at hr
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_,hc,h'⟩ := testWord_sound pre h hw
  split at rest
  · rename_i hz
    cases rest
    exact ⟨_, Step.ifFalse hc hz, h'⟩
  · rename_i hn
    obtain ⟨_,he,h''⟩ := good pre h' rest
    exact ⟨_, Step.ifTrue hc hn he, h''⟩

theorem dispatch_sound (good : EngineSound ctx m s V go) (pre : Preconditions ctx m s funs V)
    {cases : List (YulSemantics.Literal × Block)} {dflt : Option Block} (h : Effects m s t σ.writes)
    (hr : dispatch ctx go σ fuel e cases dflt = some τ) :
    Executes m s t funs V σ τ (.stmt (.switch e cases dflt)) := by
  unfold dispatch at hr
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_,hc,h'⟩ := testWord_sound pre h hw
  obtain ⟨_,he,h''⟩ := good pre h' rest
  have eq : YulSemantics.selectSwitch evm w cases dflt =
      YulSemantics.selectSwitch (Dialect c gas) w cases dflt := by
    unfold YulSemantics.selectSwitch
    split <;> rename_i hsel <;> rw [hsel]
  rw [eq] at he
  exact ⟨_, Step.switchExec hc he, h''⟩

theorem iteration_sound (good : EngineSound ctx m s V go) (pre : Preconditions ctx m s funs V)
    (h : Effects m s t σ.writes) (hr : iteration ctx go σ fuel e post body = some τ) :
    Executes m s t funs V σ τ (.loop e post body) := by
  unfold iteration at hr
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨_,hc,h'⟩ := testWord_sound pre h hw
  split at rest
  · rename_i hz
    cases rest
    exact ⟨_, Step.loopDone hc hz, h'⟩
  · rename_i hn
    obtain ⟨a,ha,rest'⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨b,hb,hl⟩ := Option.bind_eq_some_iff.mp rest'
    obtain ⟨_,he,h''⟩ := good pre h' ha
    obtain ⟨_,hp,h'''⟩ := good pre h'' hb
    obtain ⟨_,hi,h''''⟩ := good pre h''' hl
    exact ⟨_, Step.loopStep hc hn he (.inl rfl) hp hi, h''''⟩

#assert_axioms start_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms iteration_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
