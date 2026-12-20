import Midfall.Compiler.Transcript.Safety

/-! Composition laws for the concrete transcript translator. The stated cost
is sufficient at every larger budget, independently of the contract runtime. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def Runs (tm k : Nat) (σ : Vars) (c : Code) (τ : Vars) (es : List Effect) : Prop :=
  ∀ fuel, k ≤ fuel → execute tm fuel σ c = some ⟨τ,es⟩

abbrev Steps (tm k : Nat) (σ : Vars) (b : Block) (τ : Vars) (es : List Effect) : Prop :=
  Runs tm k σ (.stmts b) τ es

abbrev Does (tm k : Nat) (σ : Vars) (s : Stmt) (τ : Vars) (es : List Effect) : Prop :=
  Runs tm k σ (.stmt s) τ es

variable {tm k j fuel : Nat} {σ τ υ ξ : Vars} {es fs gs : List Effect}
  {c : Code} {s : Stmt} {b z init post body : Block} {cond : Expr}

theorem Runs.more (h : Runs tm k σ c τ es) (hk : k ≤ j) : Runs tm j σ c τ es :=
  fun _ hf => h _ (hk.trans hf)

theorem Runs.change (h : Runs tm k σ c τ es) (hk : k ≤ j) (hv : τ = υ) (he : es = fs) :
    Runs tm j σ c υ fs := hv ▸ he ▸ h.more hk

theorem empty (tm : Nat) (σ : Vars) : Steps tm 1 σ [] σ [] := by
  rintro (_|f) h
  · omega
  · rfl

theorem cons (ha : Does tm k σ s τ es) (hb : Steps tm j τ b υ fs) :
    Steps tm (max k j + 1) σ (s::b) υ (es ++ fs) := by
  rintro (_|f) h
  · omega
  · rw [execute,step,ha f (by omega)]
    simp only [Option.bind_eq_bind,Option.bind_some,hb f (by omega)]
    rfl

theorem single (ha : Does tm k σ s τ es) : Steps tm (k+1) σ [s] τ es := by
  have hp : 1 ≤ k := by
    by_contra! hz
    have he := ha 0 (by omega)
    cases he
  exact (cons ha (empty tm τ)).change (by omega) rfl (List.append_nil _)

theorem size {x : Result} (h : execute tm fuel σ (.stmts b) = some x) : b.length < fuel := by
  induction b generalizing fuel σ x with
  | nil =>
    cases fuel with
    | zero => cases h
    | succ f => simp
  | cons s b ih =>
    cases fuel with
    | zero => cases h
    | succ f =>
      rw [execute,step] at h
      obtain ⟨y,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
      exact Nat.succ_lt_succ (ih hz)

private theorem splice {x : Result}
    (ha : execute tm fuel σ (.stmts b) = some x)
    (hb : execute tm (fuel - b.length) x.vars (.stmts z) = some ⟨υ,fs⟩) :
    execute tm fuel σ (.stmts (b ++ z)) = some ⟨υ,x.effects ++ fs⟩ := by
  induction b generalizing fuel σ x with
  | nil =>
    cases fuel with
    | zero => cases ha
    | succ f =>
      cases ha
      exact hb
  | cons y b ih =>
    cases fuel with
    | zero => cases ha
    | succ f =>
      rw [execute,step] at ha
      obtain ⟨r,hr,ht⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨u,hu,eq⟩ := Option.bind_eq_some_iff.mp ht
      cases eq
      have ht := ih hu (by simpa only [List.length_cons,Result.follow,Nat.add_sub_add_right] using hb)
      rw [List.cons_append,execute,step,hr]
      simp only [Option.bind_eq_bind,Option.bind_some,ht,Option.pure_def,Result.follow,List.append_assoc]

theorem append (ha : Steps tm k σ b τ es) (hb : Steps tm j τ z υ fs) :
    Steps tm (k+j) σ (b ++ z) υ (es ++ fs) := by
  have hs := size (ha k (le_refl _))
  intro f hf
  exact splice (ha f (by omega)) (hb _ (by omega))

theorem scope (h : Steps tm k σ b τ es) (hl : Opening.localOnly b = true) (hp : pop σ τ = υ) :
    Does tm (k+1) σ (yblock b) υ es := by
  rintro (_|f) hf
  · omega
  · rw [yblock,execute,step,one,block,ite_eq_left hl,h _ (by omega)]
    simp [Result.endScope,hp]

theorem loop_exit (he : ∀ f, k ≤ f → test σ f cond = some 0) :
    Runs tm (k+1) σ (.loop cond post body) σ [] := by
  rintro (_|f) hf
  · omega
  · rw [execute,step,iteration,he _ (by omega)]
    rfl

theorem loop_next {w : U256} (he : ∀ f, k ≤ f → test σ f cond = some w) (hw : w ≠ 0)
    (hb : Does tm k σ (yblock body) τ es) (hp : Does tm k τ (yblock post) υ fs)
    (hn : Runs tm k υ (.loop cond post body) ξ gs) :
    Runs tm (k+1) σ (.loop cond post body) ξ (es ++ (fs ++ gs)) := by
  rintro (_|f) hf
  · omega
  · have hk : k ≤ f := by omega
    rw [execute,step,iteration,he _ hk]
    simp only [Option.bind_eq_bind,Option.bind_some,hw,↓reduceIte,
      show execute tm f σ (.stmt (.block body)) = _ from hb f hk,
      show execute tm f τ (.stmt (.block post)) = _ from hp f hk,hn f hk]
    rfl

theorem loop_start (hl : Opening.localOnly init = true)
    (hi : Steps tm k σ init τ es) (hr : Runs tm k τ (.loop cond post body) υ fs)
    (hp : pop σ υ = ξ) : Does tm (k+1) σ (yfor init cond post body) ξ (es ++ fs) := by
  rintro (_|f) hf
  · omega
  · have hk : k ≤ f := by omega
    rw [yfor,execute,step,one,start,ite_eq_left hl,hi f hk]
    simp only [Option.bind_eq_bind,Option.bind_some,hr f hk,Option.pure_def,Result.follow,
      Result.endScope,hp]

#assert_axioms append [propext, Classical.choice, Quot.sound] native []
#assert_axioms loop_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms loop_start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
