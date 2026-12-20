import Midfall.Compiler.Transcript.Point

/-! Check every right-hand side against the current scope. The callee observes
the memory resulting from right-to-left argument evaluation. -/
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

def invoke (tm : Nat) (fn : String) : List Val → Option (Atom × List Effect)
  | [] => if fn = "transcript_init" then some (.lit (word tm),[]) else none
  | [.atom (.lit buf),v] =>
    if fn = "common_word" then some (.lit (buf+32),[.store buf.toNat v])
    else do
      let p ← v.literal
      if fn = "common_uncompressed_g1" ∧ p.toNat + 96 < 2^256 then
        some (.lit (buf+128),[.point buf.toNat p.toNat])
      else if fn = "squeeze_to" then
        some (.lit (word tm+32),[.squeeze (word tm).toNat (buf-word tm).toNat p.toNat])
      else none
  | _ => none

def plainArg (σ : Vars) (fuel : Nat) (e : Expr) : Option (Atom × List Effect) := do
  let v ← eval σ fuel e
  let a ← v.local?
  pure (a,[])

def rhs (tm : Nat) (σ : Vars) (fuel : Nat) : Expr → Option (Atom × List Effect)
  | .call fn es => do
    let vs ← args (eval σ fuel) es
    invoke tm fn vs
  | e => plainArg σ fuel e

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}

variable {fn : String} {vs : List Val} {xs : List Effect} {e : Expr} {fuel : Nat}

theorem invoke_sound (routines : Routines tm funs) (env : Env cd t)
    (ha : EvalArgs (Dialect c gas) funs V s es (.vals (vs.map (Val.value cd t.memory)) t))
    (hv : Valid cd xs) (h : invoke tm fn vs = some (a,xs)) :
    ∃ u, EvalExpr (Dialect c gas) funs V s (.call fn es) (.vals [a.value cd] u) ∧
      Same t u (applyAll cd t.memory xs) ∧ Clean cd xs := by
  unfold invoke at h
  split at h
  · split at h
    · subst fn
      cases h
      exact ⟨_,init_call routines ha,.refl t,by simp [Clean,guards,FieldWords]⟩
    contradiction
  · rename_i buf v
    change EvalArgs (Dialect c gas) funs V s es (.vals [buf,v.value cd t.memory] t) at ha
    split at h
    · subst fn
      cases h
      exact ⟨_,store_call routines ha,rfl,by simp [Clean,guards,FieldWords]⟩
    obtain ⟨p,hp,hr⟩ := Option.bind_eq_some_iff.mp h
    rw [Val.literal_sound hp] at ha
    split at hr
    · rename_i hi
      obtain ⟨rfl,small⟩ := hi
      cases hr
      have hw := hv p.toNat (by simp [points])
      exact ⟨_,point_call routines env ha small hw,copy_ok env _ _,
        by simp [Clean,guards,FieldWords]⟩
    split at hr
    · subst fn
      cases hr
      exact ⟨_,squeeze_call routines ha,rotated_ok env _ _ _,
        by simp [Clean,guards,FieldWords]⟩
    contradiction
  contradiction

theorem plain_sound (env : Env cd s) (h : plainArg σ fuel e = some (a,xs)) :
    ∃ t, EvalExpr (Dialect c gas) funs (bindings cd V σ) s e (.vals [a.value cd] t) ∧
      Same s t (applyAll cd s.memory xs) ∧ Clean cd xs := by
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp hr
  cases he
  obtain ⟨t,ht,st⟩ := eval_sound (funs := funs) (V := V) fuel env hv
  rw [Val.local_sound hb] at ht
  exact ⟨t,ht,st,by simp [Clean,guards,FieldWords]⟩

theorem rhs_sound (hf : Routines tm funs) (env : Env cd s)
    (hv : Valid cd xs) (h : rhs tm σ fuel e = some (a,xs)) :
    ∃ t, EvalExpr (Dialect c gas) funs (bindings cd V σ) s e (.vals [a.value cd] t) ∧
      Same s t (applyAll cd s.memory xs) ∧ Clean cd xs := by
  unfold rhs at h
  split at h
  · rename_i fn es
    obtain ⟨vs,hvs,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,st⟩ := args_sound (eval_sound (funs := funs) (V := V) fuel) env hvs
    have hargs : EvalArgs (Dialect c gas) funs (bindings cd V σ) s es
        (.vals (vs.map (Val.value cd t.memory)) t) := by rw [st.memory]; exact ht
    obtain ⟨u,hu,tu,hc⟩ := invoke_sound hf (env.next st) hargs hv hr
    rw [st.memory] at tu
    exact ⟨u,hu,st.trans tu,hc⟩
  · exact plain_sound env h

#assert_axioms invoke_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms plain_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms rhs_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
