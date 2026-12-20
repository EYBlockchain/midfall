import Midfall.Compiler.Scope.Sites
import Midfall.Compiler.Scope.Language

/-!
Link lexical signatures to the vendored hoister and `lookupFun`.
A signature match here produces a concrete declaration, its unique
binding in the whole lexical stack, and its actual definition scope.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

variable {γ : Ctx} {k fuel : Nat} {e t : E} {s u : S} {a b : Body}

variable {D : Dialect} {fn : String} {env : FunEnv D}
  {δ : Ctx} {n : Nat} {vars : Names} {cs : Table}

def signature (d : FDecl D) : Signature := (d.params.length,d.rets.length)

def signatures (f : FunEnv D) : Prototypes :=
  f.flatten.map fun p => (p.1,signature p.2)

theorem signatures_cons (fs : FScope D) (f : FunEnv D) :
    signatures (fs::f) = (fs.map fun p => (p.1,signature p.2)) ++ signatures f := by
  simp [signatures]

theorem signatures_hoist (L : Interpretation) (c : ExternalCalls) (gas : ExternalGas)
    (f : FunEnv (machine L c gas)) (a : Body) :
    signatures (hoist (machine L c gas) a :: f) = prototypes a ++ signatures f := by
  rw [signatures_cons]
  congr 1
  induction a with
  | nil => rfl
  | cons s a ih =>
    cases s <;> simp only [hoist,List.filterMap_cons,List.map_cons] at * <;>
      first | exact ih | exact congrArg (List.cons _) ih

theorem signatures_names (f : FunEnv D) :
    (signatures f).map Prod.fst = f.flatten.map Prod.fst := by
  simp [signatures,Function.comp_def]

private theorem frame_find (fs : FScope D) (x : String) :
    (fs.find? (fun p => p.1 = x)).map (fun p => signature p.2) =
    (fs.map fun p => (p.1,signature p.2)).lookup x := by
  induction fs with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨y,d⟩ := p
    by_cases h : x = y
    · subst y; simp
    · have hb : (x == y) = false := by simp [h]
      simp [List.lookup_cons,Ne.symm h,hb,ih]

theorem lookup_signature (f : FunEnv D) (x : String) :
    (lookupFun f x).map (fun p => signature p.1) = (signatures f).lookup x := by
  induction f with
  | nil => rfl
  | cons fs f ih =>
    rw [lookupFun,signatures_cons,List.lookup_append,← frame_find]
    cases fs.find? (fun p => p.1 = x) with
    | none => exact ih
    | some p => rfl

theorem lookup_occurs {d : FDecl D} {defEnv : FunEnv D}
    (hl : lookupFun env fn = some (d,defEnv)) : (fn,d) ∈ env.flatten := by
  induction env with
  | nil => contradiction
  | cons fs env ih =>
    rw [lookupFun] at hl
    rw [List.flatten_cons,List.mem_append]
    cases hf : fs.find? (fun p => p.1 = fn) with
    | none => rw [hf] at hl; exact Or.inr (ih hl)
    | some p =>
      obtain ⟨n,decl⟩ := p
      have ok := List.find?_some hf
      have he : n = fn := of_decide_eq_true ok
      subst n
      rw [hf] at hl
      cases hl
      exact Or.inl (List.mem_of_find?_eq_some hf)

theorem unique_binding {α : Type} {pairs : List (String × α)}
    (hk : (pairs.map Prod.fst).Nodup) {x : String} {u : α} (hu : (x,u) ∈ pairs) :
    ∃! v, (x,v) ∈ pairs := by
  refine ⟨u,hu,fun v hv => ?_⟩
  exact (Prod.mk.inj ((List.nodup_map_iff_inj_on hk.of_map).mp hk _ hv _ hu rfl)).2

theorem lookup_result (hc : γ.Good) (hs : signatures env = γ.functions)
    {arity : Signature} (hl : γ.functions.lookup fn = some arity) :
    (∃ d scope, lookupFun env fn = some (d,scope) ∧ signature d = arity) ∧
    ∃! d, (fn,d) ∈ env.flatten := by
  rw [← hs,← lookup_signature] at hl
  cases he : lookupFun env fn with
  | none => rw [he] at hl; contradiction
  | some pair =>
    obtain ⟨d,scope⟩ := pair
    rw [he] at hl
    have hk := hc.functions
    rw [← hs,signatures_names] at hk
    exact ⟨⟨d,scope,rfl,Option.some.inj hl⟩,unique_binding hk (lookup_occurs he)⟩

theorem Resolved.helper {es : List E} (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ k (.call fn es))
    (hs : signatures env = δ.functions) :
    SafeName fn ∧ (∃ d scope, lookupFun env fn = some (d,scope) ∧
      d.params.length = es.length ∧ d.rets.length = k) ∧
    ∃! d, (fn,d) ∈ env.flatten := by
  obtain ⟨hc,_,hr⟩ := h.reads site
  cases hr with
  | call safe ha _ _ =>
    obtain ⟨⟨d,scope,hl,he⟩,hu⟩ := lookup_result hc hs ha
    exact ⟨safe,⟨d,scope,hl,Prod.mk.inj he⟩,hu⟩

theorem Resolved.operation {op : Op} {es : List E} (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ k (.builtin op es)) :
    mkCall (opName op) es = .builtin op es ∧ builtin op = some (es.length,k) := by
  obtain ⟨_,_,hr⟩ := h.reads site
  cases hr with
  | builtin ha _ _ => exact ⟨builtin_call _ _,ha⟩

#assert_axioms signatures_hoist [propext, Quot.sound] native []
#assert_axioms lookup_signature [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_occurs [propext] native []
#assert_axioms unique_binding [propext, Quot.sound] native []
#assert_axioms lookup_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.helper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.operation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

