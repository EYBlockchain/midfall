import Midfall.Compiler.Scope.Contexts

/-!
An occurrence is specified on the original tree alone. There is no
validation premise in the definitions of statement and read sites.
Positive checks imply a typing derivation and a duplicate-free
environment at *every* such site.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

inductive Nested (γ : Ctx) : S → Ctx → Body → Prop
  | block {b} : Nested γ (.block b) γ b
  | helper {f ps rs a} : Nested γ (.funDef f ps rs a) (γ.fn ps rs) a
  | cond {e b} : Nested γ (.cond e b) γ b
  | arm {e cs d l b} (mem : (l,b) ∈ cs) : Nested γ (.switch e cs d) γ b
  | default {e cs b} : Nested γ (.switch e cs (some b)) γ b
  | before {i e p b} : Nested γ (.forLoop i e p b) (γ.loop false true) i
  | post {i e p b} : Nested γ (.forLoop i e p b) ((γ.afterAll i).loop false) p
  | body {i e p b} : Nested γ (.forLoop i e p b) ((γ.afterAll i).loop true) b

inductive Site : Ctx → Body → Ctx → S → Prop
  | head {γ s ss} : Site γ (s::ss) γ s
  | tail {γ s ss δ t} (site : Site (γ.after s) ss δ t) : Site γ (s::ss) δ t
  | nested {γ s ss κ b δ t} (inside : Nested γ s κ b) (site : Site (κ.enter b) b δ t) :
      Site γ (s::ss) δ t

inductive RootRead (γ : Ctx) : S → Ctx → Nat → E → Prop
  | init {xs e} : RootRead γ (.letDecl xs (some e)) γ xs.length e
  | assign {xs e} : RootRead γ (.assign xs e) γ xs.length e
  | cond {e b} : RootRead γ (.cond e b) γ 1 e
  | switch {e cs d} : RootRead γ (.switch e cs d) γ 1 e
  | test {i e p b} : RootRead γ (.forLoop i e p b) (γ.afterAll i) 1 e
  | effect {e} : RootRead γ (.exprStmt e) γ 0 e

inductive Subexpr : Nat → E → Nat → E → Prop
  | self {k e} : Subexpr k e k e
  | builtin {op es e k n t} (member : e ∈ es) (child : Subexpr 1 e n t) :
      Subexpr k (.builtin op es) n t
  | call {f es e k n t} (member : e ∈ es) (child : Subexpr 1 e n t) :
      Subexpr k (.call f es) n t

def ReadSite (γ : Ctx) (a : Body) (δ : Ctx) (n : Nat) (t : E) : Prop :=
  ∃ κ s k e, Site γ a κ s ∧ RootRead κ s δ k e ∧ Subexpr k e n t

variable {γ : Ctx} {k fuel : Nat} {e t : E} {s u : S} {a b : Body}

variable {δ : Ctx} {n : Nat} {vars : Names} {cs : Table}

theorem zip_left {α β : Type} {xs : List α} {ys : List β} {x : α}
    (h : x ∈ xs) (hn : xs.length = ys.length) : ∃ y, (x,y) ∈ xs.zip ys := by
  rw [← List.map_fst_zip hn.le] at h
  obtain ⟨⟨a,b⟩,hm,hx⟩ := List.mem_map.mp h
  cases hx
  exact ⟨b,hm⟩

theorem Nested.valid (inside : Nested γ s δ a) (h : γ.Good) (line : Line γ s u) :
    δ.Good ∧ ∃ b, Region δ a b := by
  cases inside with
  | block => cases line with | block region => exact ⟨h,_,region⟩
  | helper =>
    cases line with
    | «function» _ _ hf reg => exact ⟨h.fn hf,_,reg⟩
  | cond => cases line with | cond _ reg => exact ⟨h,_,reg⟩
  | arm hm =>
    cases line with
    | «switch» _ _ hl _ arms _ _ =>
      obtain ⟨y,hy⟩ := zip_left hm hl
      exact ⟨h,_,arms _ hy⟩
  | «default» =>
    cases line with
    | «switch» _ _ _ _ _ _ hd => exact ⟨h,_,hd⟩
  | before =>
    cases line with
    | loop _ hi _ _ _ => exact ⟨h.loop false true,_,hi⟩
  | post =>
    cases line with
    | loop hf hi _ hp _ => exact ⟨(h.initialized hf hi).loop false,_,hp⟩
  | body =>
    cases line with
    | loop hf hi _ _ hb => exact ⟨(h.initialized hf hi).loop true,_,hb⟩

theorem Site.valid (site : Site γ a δ s) (h : γ.Good) (walk : Spine γ a b) :
    δ.Good ∧ ∃ t, Line δ s t := by
  induction site generalizing b with
  | head => cases walk with | cons hh _ => exact ⟨h,_,hh⟩
  | tail _ ih =>
    cases walk with
    | cons hh ht => exact ih (h.next hh) ht
  | nested inner _ ih =>
    cases walk with
    | cons hh _ =>
      obtain ⟨hc,_,hr⟩ := inner.valid h hh
      cases hr with
      | block hf hs => exact ih (hc.enter hf) hs

theorem RootRead.valid (site : RootRead γ s δ k e) (h : γ.Good) (line : Line γ s u) :
    δ.Good ∧ ∃ t, Read δ k e t := by
  cases site with
  | init => cases line with | init _ _ hr => exact ⟨h,_,hr⟩
  | assign => cases line with | assign _ hr => exact ⟨h,_,hr⟩
  | cond => cases line with | cond hr _ => exact ⟨h,_,hr⟩
  | «switch» => cases line with | «switch» hr _ _ _ _ _ _ => exact ⟨h,_,hr⟩
  | test => cases line with | loop hf hi hr _ _ => exact ⟨h.initialized hf hi,_,hr⟩
  | effect => cases line with | effect hr => exact ⟨h,_,hr⟩

theorem Subexpr.valid {other : E} (sub : Subexpr k e n t) (h : Read γ k e other) :
    ∃ y, Read γ n t y := by
  induction sub generalizing other with
  | self => exact ⟨_,h⟩
  | builtin hm _ ih =>
    cases h with
    | builtin _ hl ha =>
      obtain ⟨_,hp⟩ := zip_left hm hl
      exact ih (ha _ hp)
  | call hm _ ih =>
    cases h with
    | call _ _ hl ha =>
      obtain ⟨_,hp⟩ := zip_left hm hl
      exact ih (ha _ hp)

theorem Resolved.sites (h : Resolved cs vars a b)
    (site : Site ((Ctx.root cs vars).enter a) a δ s) :
    δ.Good ∧ ∃ t, Line δ s t := by
  cases h.derivation with
  | block hf hs => exact site.valid (h.root.enter hf) hs

theorem Resolved.reads (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ n t) :
    δ.Good ∧ ∃ y, Read δ n t y := by
  obtain ⟨κ,s,k,e,hs,hr,he⟩ := site
  obtain ⟨hk,_,hl⟩ := h.sites hs
  obtain ⟨hd,_,ht⟩ := hr.valid hk hl
  exact ⟨hd,he.valid ht⟩

#assert_axioms zip_left [propext, Quot.sound] native []
#assert_axioms Site.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms RootRead.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Subexpr.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.reads [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

