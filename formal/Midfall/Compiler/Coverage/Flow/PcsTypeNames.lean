import Midfall.Compiler.Coverage.Flow.PcsReady

/-! An exact name environment for PCS template checking, separating constant declarations from generated numbered families. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

abbrev Pool := String → Nat → Prop

def empty : Pool := fun _ _ => False

def mark (v : Pool) (x : String) (i : Nat) : Pool :=
  fun y j => y = x ∧ j = i ∨ v y j

structure Env where
  fixed : Names
  tags : Pool

def Env.start : Env := ⟨[],empty⟩
def Env.add (e : Env) (x : String) : Env := ⟨x :: e.fixed,e.tags⟩
def Env.put (e : Env) (s : String) (i : Nat) : Env := ⟨e.fixed,mark e.tags s i⟩
def Env.set (e : Env) (v : Pool) : Env := ⟨e.fixed,v⟩

def Env.Var (e : Env) (x : String) : Prop :=
  x ∈ e.fixed ∨ x ∈ main.vars ∨ ∃ s ∈ stems, ∃ i, e.tags s i ∧ x = numbered s i

def Static (xs : Names) (x : String) : Prop :=
  atom x = true ∧ Name x ∧ stem x ∉ stems ∧ x ∉ xs ∧ x ∉ main.used

instance (xs : Names) (x : String) : Decidable (Static xs x) := by
  unfold Static; infer_instance

structure Fits (e : Env) (γ : Ctx) : Prop where
  constants : γ.constants = []
  functions : γ.functions = main.functions
  hidden : γ.hidden = main.hidden
  fixed : ∀ x ∈ e.fixed, stem x ∉ stems
  member : ∀ x, x ∈ γ.vars ↔ e.Var x

variable {e f g : Env} {v : Pool}

theorem initial : Fits Env.start main := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro x hx; contradiction
  · intro x; simp [Env.start,Env.Var,empty]

theorem Fits.used (h : Fits e γ) (x : String) :
    x ∈ γ.used ↔ e.Var x ∨ x ∈ main.used := by
  have hx : x ∈ main.vars → e.Var x := fun hv => .inr (.inl hv)
  rw [Ctx.used,h.functions,h.hidden,h.constants,show ([] : Source.Table) = main.constants from rfl]
  simp only [Ctx.used,List.mem_append,h.member]
  tauto

theorem Fits.loop (h : Fits e γ) (inside init : Bool) : Fits e (γ.loop inside init) :=
  ⟨h.constants,h.functions,h.hidden,h.fixed,h.member⟩

theorem Fits.bind (h : Fits e γ) (hf : Static e.fixed s) (x : E) :
    Fits (e.add s) (γ.after (ylet s x)) := by
  refine ⟨h.constants,h.functions,h.hidden,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hf.2.2.1
    · exact h.fixed _ ht
  · intro t
    change t ∈ s :: γ.vars ↔ _
    simp only [List.mem_cons,h.member,Env.add,Env.Var,or_assoc]

theorem Fits.put (h : Fits e γ) (hs : s ∈ stems) (i : Nat) (x : E) :
    Fits (e.put s i) (γ.after (ylet (numbered s i) x)) := by
  refine ⟨h.constants,h.functions,h.hidden,h.fixed,?_⟩
  intro t
  change t ∈ numbered s i :: γ.vars ↔ _
  simp only [List.mem_cons,h.member,Env.put,Env.Var,mark]
  constructor
  · rintro (rfl|h|h|⟨a,ha,j,hj,rfl⟩)
    · exact .inr (.inr ⟨s,hs,i,.inl ⟨rfl,rfl⟩,rfl⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨a,ha,j,.inr hj,rfl⟩)
  · rintro (h|h|⟨a,ha,j,hj,rfl⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    rcases hj with ⟨rfl,rfl⟩|hj
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨a,ha,j,hj,rfl⟩))

theorem Fits.fresh (h : Fits e γ) (hf : Static e.fixed s) :
    Syntax.Typing.Free γ [s] := by
  refine ⟨by simp [Syntax.Typing.Local,hf.1],by simp,?_⟩
  intro x hx
  cases List.mem_singleton.mp hx
  refine ⟨hf.2.1,fun hm => ?_⟩
  rcases (h.used _).mp hm with (hp|hp|⟨t,ht,i,_,he⟩)|hp
  · exact hf.2.2.2.1 hp
  · exact hf.2.2.2.2 (by simp [Ctx.used,hp])
  · exact hf.2.2.1 (by rw [he,numbered,PcsText.stem_eq ht]; exact ht)
  · exact hf.2.2.2.2 hp

theorem main_static : ∀ x ∈ main.used, stem x ∉ stems := by decide +kernel

theorem Fits.fresh_id (h : Fits e γ) (hs : s ∈ stems) (hi : ¬ e.tags s i) :
    Syntax.Typing.Free γ [numbered s i] := by
  have ht : stem (numbered s i) ∈ stems := by rw [numbered,PcsText.stem_eq hs]; exact hs
  refine ⟨by simp only [Syntax.Typing.Local,numbered,List.all_cons,List.all_nil,PcsText.suffix_atom hs,Bool.and_self],by simp,?_⟩
  intro x hx
  cases List.mem_singleton.mp hx
  refine ⟨PcsText.suffix_name hs i,fun hm => ?_⟩
  rcases (h.used _).mp hm with (hp|hp|⟨t,ht',j,hj,he⟩)|hp
  · exact h.fixed _ hp ht
  · exact main_static _ (by simp [Ctx.used,hp]) ht
  · obtain ⟨rfl,rfl⟩ := (PcsText.inj hs ht').mp he
    exact hi hj
  · exact main_static _ hp ht

theorem Env.Var.number (hs : s ∈ stems) (hi : e.tags s i) : e.Var (numbered s i) :=
  .inr (.inr ⟨s,hs,i,hi,rfl⟩)

theorem Env.Var.fix (h : s ∈ e.fixed) : e.Var s := .inl h

theorem Env.Var.outer (h : s ∈ main.vars) : e.Var s := .inr (.inl h)

#assert_axioms Fits.fresh_id [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fits.bind [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
