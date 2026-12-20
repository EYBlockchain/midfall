import Midfall.Compiler.Coverage.SyntaxTyping

/-! Relation between a symbolic name environment and a concrete scope during constant substitution. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

theorem Local.mem (h : Local xs) (hx : x ∈ xs) : atom x = true := List.all_eq_true.mp h x hx

theorem local_append : Local (xs ++ ys) ↔ Local xs ∧ Local ys := by
  rw [Local,List.all_append,Bool.and_eq_true]; rfl

theorem Local.append (h : Local xs) (h' : Local ys) : Local (xs ++ ys) :=
  local_append.mpr ⟨h,h'⟩

structure Supply (a : Names) (cs : Table) : Prop where
  get : ∀ x ∈ a, ∃ n, cs.lookup x = some n ∧ n < 2^256
  disjoint : ∀ x, atom x = true → x ∉ cs.map Prod.fst

theorem Supply.none (h : Supply a cs) (hx : atom x = true) : cs.lookup x = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  simpa using (show x ≠ p.1 from fun he =>
    h.disjoint x hx (List.mem_map.mpr ⟨p,hp,he.symm⟩))

theorem Supply.far (h : Supply a cs) (hx : x ∈ a) (hs : Local sh) : x ∉ sh := by
  intro he
  have hn := h.none (hs.mem he)
  obtain ⟨n,hg,_⟩ := h.get x hx
  simp [hg] at hn

structure Bridge (a : Names) (γ δ : Ctx) : Prop where
  supply : Supply a δ.constants
  locals : Local δ.vars
  vars : γ.vars ⊆ δ.vars
  used : ∀ x, atom x = true → x ∈ δ.used → x ∈ γ.used
  funs : ∀ f k, γ.functions.lookup f = some k → δ.functions.lookup f = some k
  funFlag : δ.inFun = γ.inFun
  loopFlag : δ.inLoop = γ.inLoop
  initFlag : δ.inInit = γ.inInit

namespace Bridge

theorem fresh (h : Bridge a γ δ) (hf : Free γ xs) : δ.Fresh xs := by
  refine ⟨hf.2.1,fun x hx => ⟨(name_iff x).mp (hf.2.2 x hx).1,?_⟩⟩
  exact fun hv => (hf.2.2 x hx).2 (h.used x (hf.1.mem hx) hv)

theorem targets (h : Bridge a γ δ) (ht : γ.Targets xs) : δ.Targets xs := by
  refine ⟨ht.1,ht.2.1,fun x hx => ⟨h.vars (ht.2.2 x hx).1,(ht.2.2 x hx).2⟩⟩

theorem targets_local (h : Bridge a γ δ) (ht : γ.Targets xs) : Local xs :=
  List.all_eq_true.mpr fun x hx => h.locals.mem (h.vars (ht.2.2 x hx).1)

theorem enter (h : Bridge a γ δ) (b : Body) : Bridge a (γ.enter b) (δ.enter b) := by
  refine ⟨h.supply,h.locals,h.vars,?_,?_,h.funFlag,h.loopFlag,h.initFlag⟩
  · intro x hx
    have hu := h.used x hx
    simp only [Ctx.enter,Ctx.used,List.map_append,List.mem_append] at hu ⊢
    tauto
  · intro f k
    simp only [Ctx.enter,List.lookup_append]
    cases (prototypes b).lookup f with
    | none => exact h.funs f k
    | some _ => exact id

theorem fn (h : Bridge a γ δ) (hl : Local (xs ++ ys)) :
    Bridge a (γ.fn xs ys) (δ.fn xs ys) := by
  refine ⟨h.supply,hl,fun _ hz => hz,?_,h.funs,rfl,rfl,rfl⟩
  intro x hx
  have hu := h.used x hx
  simp only [Ctx.fn,Ctx.used,List.mem_append] at hu ⊢
  tauto

theorem loop (h : Bridge a γ δ) (i j : Bool) : Bridge a (γ.loop i j) (δ.loop i j) :=
  ⟨h.supply,h.locals,h.vars,h.used,h.funs,congrArg (· && i) h.funFlag,rfl,rfl⟩

theorem after (h : Bridge a γ δ) (hl : Local (boundOf s)) :
    Bridge a (γ.after s) (δ.after s) := by
  cases s <;> try exact h
  case letDecl ys _ =>
    refine ⟨h.supply,Local.append hl h.locals,?_,?_,h.funs,h.funFlag,h.loopFlag,h.initFlag⟩
    · intro x hx
      simp only [Ctx.after,List.mem_append] at hx ⊢
      exact hx.imp id (fun hy => h.vars hy)
    · intro x hx
      have hu := h.used x hx
      simp only [Ctx.after,Ctx.used,List.mem_append] at hu ⊢
      tauto

theorem afterAll (h : Bridge a γ δ) (hl : Local (b.flatMap boundOf)) :
    Bridge a (γ.afterAll b) (δ.afterAll b) := by
  induction b generalizing γ δ with
  | nil => exact h
  | cons s b ih =>
    rw [List.flatMap_cons,local_append] at hl
    exact ih (h.after hl.1) hl.2

end Bridge
#assert_axioms Supply.none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bridge.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bridge.fn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bridge.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bridge.afterAll [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
