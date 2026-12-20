import Midfall.Compiler.Transcript.Engine

/-! Static specialization of loops and lexical scopes preserves both normal
completion and early exit. The result is a derivation in the Yul semantics. -/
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

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}
variable {ρ : Result} {e : Expr} {fuel : Nat} {op : Opcode} {code : Code}
  {init body post : Block}
variable {go : Engine} {i j k : Result}

theorem sequence_sound (good : EngineSound tm cd V go) (hf : Routines tm funs)
    (env : Env cd s) {stmt : Stmt} (ha : go σ (.stmt stmt) = some i)
    (hb : go i.vars (.stmts body) = some j) (hv : Valid cd (i.follow j).effects) :
    Executed cd s funs V σ (i.follow j) (.stmts (stmt :: body)) := by
  obtain ⟨va,vb⟩ := (valid_append (xs := i.effects) (ys := j.effects)).mp hv
  rcases good hf env va ha with ⟨ca,t,ht,st⟩ | ⟨ca,W,t,bs,ht,hh⟩
  · rcases good hf (env.next st) vb hb with ⟨cb,u,hu,tu⟩ | ⟨cb,W,u,bs,hu,hh⟩
    · exact .inl ⟨clean_append.mpr ⟨ca,cb⟩,u,Step.seqCons ht hu,followed st tu⟩
    · exact .inr ⟨fun h => cb (clean_append.mp h).2,W,u,bs,Step.seqCons ht hu,hh⟩
  · exact .inr ⟨fun h => ca (clean_append.mp h).1,W,t,bs,Step.seqStop ht (by decide),hh⟩

theorem iteration_sound (good : EngineSound tm cd V go) (hf : Routines tm funs)
    (env : Env cd s) (hv : Valid cd ρ.effects)
    (h : iteration go σ fuel e post body = some ρ) :
    Executed cd s funs V σ ρ (.loop e post body) := by
  unfold iteration at h
  obtain ⟨w,hw,hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,st⟩ := test_sound (funs := funs) (V := V) env hw
  split at hr
  · rename_i hz
    cases hr
    exact plain_ok (Step.loopDone ht hz) st
  rename_i hn
  obtain ⟨a,ha,h1⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨b,hb,h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨d,hd,he⟩ := Option.bind_eq_some_iff.mp h2
  cases he
  change Valid cd (a.effects ++ (b.effects ++ d.effects)) at hv
  rw [valid_append,valid_append] at hv
  have hg : Clean cd (a.follow (b.follow d)).effects ↔
      Clean cd a.effects ∧ Clean cd b.effects ∧ Clean cd d.effects := by
    simp only [Result.follow,clean_append]
  rcases good hf (env.next st) hv.1 ha with ⟨ca,u,hu,tu⟩ | ⟨ca,W,u,bs,hu,hh⟩
  · rcases good hf ((env.next st).next tu) hv.2.1 hb with ⟨cb,v,hv',uv⟩ | ⟨cb,W,v,bs,hv',hh⟩
    · rcases good hf (((env.next st).next tu).next uv) hv.2.2 hd with
        ⟨cc,y,hy,vy⟩ | ⟨cc,W,y,bs,hy,hh⟩
      · have hty := followed tu (followed uv vy)
        rw [st.memory] at hty
        exact .inl ⟨hg.mpr ⟨ca,cb,cc⟩,y,Step.loopStep ht hn hu (.inl rfl) hv' hy,st.trans hty⟩
      · exact .inr ⟨fun h => cc (hg.mp h).2.2,W,y,bs,Step.loopStep ht hn hu (.inl rfl) hv' hy,hh⟩
    · exact .inr ⟨fun h => cb (hg.mp h).2.1,W,v,bs,
        Step.loopPostHalt ht hn hu (.inl rfl) hv',hh⟩
  · exact .inr ⟨fun h => ca (hg.mp h).1,W,u,bs,Step.loopBodyHalt ht hn hu,hh⟩

theorem one_sound {stmt : Stmt} (good : EngineSound tm cd V go) (hf : Routines tm funs)
    (env : Env cd s) (hv : Valid cd ρ.effects) (h : one tm go σ fuel stmt = some ρ) :
    Executed cd s funs V σ ρ (.stmt stmt) := by
  unfold one at h
  split at h
  · exact block_sound good hf env hv h
  · exact declare_sound hf env hv h
  · exact assign_sound hf env hv h
  · exact perform_sound env h
  · exact guard_sound hf env h
  · exact start_sound good hf env hv h
  contradiction

theorem step_sound (good : EngineSound tm cd V go) (fuel : Nat) :
    EngineSound tm cd V (step tm go fuel) := by
  intro funs s σ ρ code hf env hv h
  unfold step at h
  split at h
  · exact one_sound good hf env hv h
  · cases h
    exact plain_ok Step.seqNil (.refl s)
  · obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hr
    cases he
    exact sequence_sound good hf env ha hb hv
  · exact iteration_sound good hf env hv h
  contradiction

theorem execute_sound (fuel : Nat) : EngineSound tm cd V (execute tm fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; contradiction
  | succ n ih => exact step_sound ih n

#assert_axioms sequence_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms iteration_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms one_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
