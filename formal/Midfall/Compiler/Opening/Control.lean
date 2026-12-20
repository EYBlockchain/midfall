import Midfall.Compiler.Opening.Engine
import Midfall.Compiler.Opening.GroupExec

/-!
Progress for statement composition, lexical scopes and rolled loops, with
early termination at the first scalar inverse of zero.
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
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


open YulSemantics (hoist)
open Vm.Execution (restore_sound)

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {s t : EvmState} {ctx : Context}
  {product : PairingProduct} {gas : ExternalGas}
  {V : VEnv (Dialect (callsOf product) gas)}
  {funs : FunEnv (Dialect (callsOf product) gas)} {σ τ : Machine} {ρ : Result}

variable {go : Engine} {fuel : Nat} {init post body : Block} {e : Expr}


structure Preconditions (ctx : Context) (ι : Inputs G) (s : EvmState)
    (funs : FunEnv (Dialect (callsOf product) gas))
    (V : VEnv (Dialect (callsOf product) gas)) : Prop where
  inputs : ctx.Holds ι s
  curve : Curve ι.codec
  inverse : HasInverse funs ctx.scratch
  mod : VEnv.get V "r" = some modulus
  success : VEnv.get V "success" = some 1

def EngineSound (ctx : Context) (ι : Inputs G) (s : EvmState)
    (V : VEnv (Dialect (callsOf product) gas)) (go : Engine) : Prop :=
  ∀ {funs : FunEnv (Dialect (callsOf product) gas)} {σ ρ t code},
    Preconditions ctx ι s funs V → Ready ι s t σ.heap → go σ code = some ρ →
    Executed ι s t funs V σ ρ code

theorem localOnly_sound {c : ExternalCalls} (h : localOnly body = true) :
    hoist (Dialect c gas) body = [] := by
  induction body with
  | nil => rfl
  | cons a rest ih =>
    simp only [localOnly,List.all_cons,Bool.and_eq_true] at h
    have tail := ih h.2
    unfold hoist at tail ⊢
    rw [List.filterMap_cons]
    cases a <;> first | exact tail | cases h.1

theorem Preconditions.extend (pre : Preconditions ctx ι s funs V) (h : localOnly body = true) :
    Preconditions ctx ι s (hoist (Dialect (callsOf product) gas) body :: funs) V :=
  {pre with inverse := pre.inverse.push (localOnly_sound h)}

theorem clean_then (m : Memory) (a b : Result) :
    Clean m (a.thenDo b).guards ↔ Clean m a.guards ∧ Clean m b.guards :=
  clean_append m _ _

theorem block_sound (good : EngineSound ctx ι s V go) (pre : Preconditions ctx ι s funs V)
    (hr : Ready ι s t σ.heap) (he : block go σ body = some ρ) :
    Executed ι s t funs V σ ρ (.stmt (.block body)) := by
  unfold block at he
  split at he
  · rename_i hh
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp he
    rcases good (pre.extend hh) hr ha with ⟨hc,u,hs,hend⟩ | ⟨hc,W,u,bs,hs,hhalt⟩
    · have hb := Step.block hs
      rw [restore_sound] at hb
      exact .inl ⟨hc,u,hb,hend⟩
    · exact .inr ⟨hc,_,u,bs,Step.block hs,hhalt⟩
  contradiction

theorem start_sound (good : EngineSound ctx ι s V go) (pre : Preconditions ctx ι s funs V)
    (hr : Ready ι s t σ.heap) (he : start go σ init e post body = some ρ) :
    Executed ι s t funs V σ ρ (.stmt (.forLoop init e post body)) := by
  unfold start at he
  split at he
  · rename_i hh
    obtain ⟨a,ha,hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨b,hb,hout⟩ := Option.bind_eq_some_iff.mp hrest
    cases hout
    rcases good (pre.extend hh) hr ha with ⟨ca,_,sa,hmid⟩ | ⟨ca,W,u,bs,sa,hhalt⟩
    · rcases good (pre.extend hh) hmid hb with ⟨cb,u,sb,hend⟩ | ⟨cb,W,u,bs,sb,hhalt⟩
      · have hf := Step.forLoop sa sb
        rw [restore_sound] at hf
        exact .inl ⟨(clean_then _ a b).mpr ⟨ca,cb⟩,u,hf,hend⟩
      · exact .inr ⟨fun h => cb ((clean_then _ a b).mp h).2,_,u,bs,Step.forLoop sa sb,hhalt⟩
    · exact .inr ⟨fun h => ca ((clean_then _ a b).mp h).1,_,u,bs,Step.forInitHalt sa,hhalt⟩
  contradiction

theorem iteration_sound (good : EngineSound ctx ι s V go) (pre : Preconditions ctx ι s funs V)
    (hr : Ready ι s t σ.heap) (he : iteration ctx go σ fuel e post body = some ρ) :
    Executed ι s t funs V σ ρ (.loop e post body) := by
  unfold iteration at he
  obtain ⟨w,hw,hrest⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hev,hready⟩ := test_sound (funs := funs) pre.inputs pre.mod hr hw
  split at hrest
  · rename_i hz
    cases hrest
    exact plain_run (Step.loopDone hev hz) hready
  rename_i hn
  obtain ⟨a,ha,hab⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨b,hb,hbc⟩ := Option.bind_eq_some_iff.mp hab
  obtain ⟨c,hc,hout⟩ := Option.bind_eq_some_iff.mp hbc
  cases hout
  have hg := clean_then ι.scalar a (b.thenDo c)
  rw [clean_then _ b c] at hg
  rcases good pre hready ha with ⟨ca,_,sa,hmid⟩ | ⟨ca,W,u,bs,sa,hhalt⟩
  · rcases good pre hmid hb with ⟨cb,_,sb,hnext⟩ | ⟨cb,W,u,bs,sb,hhalt⟩
    · rcases good pre hnext hc with ⟨cc,u,sc,hend⟩ | ⟨cc,W,u,bs,sc,hhalt⟩
      · exact .inl ⟨hg.mpr ⟨ca,cb,cc⟩,u,Step.loopStep hev hn sa (.inl rfl) sb sc,hend⟩
      · exact .inr ⟨fun h => cc (hg.mp h).2.2,W,u,bs,
          Step.loopStep hev hn sa (.inl rfl) sb sc,hhalt⟩
    · exact .inr ⟨fun h => cb (hg.mp h).2.1,W,u,bs,
        Step.loopPostHalt hev hn sa (.inl rfl) sb,hhalt⟩
  · exact .inr ⟨fun h => ca (hg.mp h).1,W,u,bs,Step.loopBodyHalt hev hn sa,hhalt⟩

theorem sequence_sound (good : EngineSound ctx ι s V go) (pre : Preconditions ctx ι s funs V)
    (hr : Ready ι s t σ.heap) {a b : Result} {stmt : Stmt}
    (ha : go σ (.stmt stmt) = some a) (hb : go a.state (.stmts body) = some b) :
    Executed ι s t funs V σ (a.thenDo b) (.stmts (stmt :: body)) := by
  rcases good pre hr ha with ⟨ca,_,sa,hmid⟩ | ⟨ca,W,u,bs,sa,hhalt⟩
  · rcases good pre hmid hb with ⟨cb,u,sb,hend⟩ | ⟨cb,W,u,bs,sb,hhalt⟩
    · exact .inl ⟨(clean_then _ a b).mpr ⟨ca,cb⟩,u,Step.seqCons sa sb,hend⟩
    · exact .inr ⟨fun h => cb ((clean_then _ a b).mp h).2,W,u,bs,Step.seqCons sa sb,hhalt⟩
  · exact .inr ⟨fun h => ca ((clean_then _ a b).mp h).1,W,u,bs,Step.seqStop sa (by decide),hhalt⟩

end Midfall.CheckedGenerator.Opening
