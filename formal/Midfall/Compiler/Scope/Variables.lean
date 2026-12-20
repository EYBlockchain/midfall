import Midfall.Compiler.Scope.Bindings
import Midfall.LoweringV3.PcsRows
import Midfall.LoweringV3.LagrangeBlock

/-!
Local and constant reads are exclusive, including inside functions.
Every emitted assignment updates live locals, never the external VK,
a constant or an unknown name. Multi-assignment writes each intended
value and preserves all names and all untargeted values.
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

open Midfall.LoweringV3.PcsRows (venv_get_set_same venv_get_set_ne)
open Midfall.LoweringV3.LagrangeBlock (venv_set_names venv_setMany_names)

variable {γ : Ctx} {k fuel : Nat} {e t : E} {s u : S} {a b : Body}

variable {D : Dialect} {V : VEnv D} {x : String}
  {δ : Ctx} {n : Nat} {vars xs : Names} {cs : Table}

theorem local_none (h : x ∉ V.map Prod.fst) : VEnv.get V x = none := by
  have hn : V.find? (fun p => p.1 = x) = none := by
    apply List.find?_eq_none.mpr
    exact fun p hp he => h (List.mem_map.mpr ⟨p,hp,of_decide_eq_true he⟩)
  rw [VEnv.get,hn]
  rfl

theorem local_found (h : x ∈ V.map Prod.fst) :
    ∃ v, (x,v) ∈ V ∧ VEnv.get V x = some v := by
  cases he : V.find? (fun p => p.1 = x) with
  | none =>
    obtain ⟨p,hp,hx⟩ := List.mem_map.mp h
    exact False.elim ((List.find?_eq_none.mp he) p hp (decide_eq_true hx))
  | some p =>
    obtain ⟨y,v⟩ := p
    have hv := List.find?_some he
    have hy : y = x := of_decide_eq_true hv
    subst y
    exact ⟨v,List.mem_of_find?_eq_some he,by rw [VEnv.get,he];rfl⟩

theorem constant_unique (h : Constants cs) (he : cs.lookup x = some n) :
    (x,n) ∈ cs ∧ ∃! v, (x,v) ∈ cs := by
  obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp he
  have hm : (x,n) ∈ a ++ (x,n)::b := List.mem_append.mpr (Or.inr List.mem_cons_self)
  exact ⟨hm,unique_binding h.1 hm⟩

theorem Resolved.identifier (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ k (.var x))
    (live : V.map Prod.fst = δ.vars) :
    k = 1 ∧ ((∃! v, (x,v) ∈ V) ∧ (∃ v, VEnv.get V x = some v) ∧
      δ.constants.lookup x = none ∧ tagExpr δ.constants (.var x) = .var x ∨
    VEnv.get V x = none ∧ (∃! v, (x,v) ∈ δ.constants) ∧
      ∃ n, δ.constants.lookup x = some n ∧ n < 2^256 ∧
        tagExpr δ.constants (.var x) = .lit (.string x)) := by
  obtain ⟨hc,_,hr⟩ := h.reads site
  cases hr with
  | «variable» hx hn =>
    rw [← live] at hx
    obtain ⟨v,hm,hv⟩ := local_found hx
    have hvn := hc.locals
    rw [← live] at hvn
    exact ⟨rfl,Or.inl ⟨unique_binding hvn hm,⟨v,hv⟩,hn,by simp [tagExpr,hn]⟩⟩
  | constant hx he hb =>
    rw [← live] at hx
    exact ⟨rfl,Or.inr ⟨local_none hx,(constant_unique hc.table he).2,
      _,he,hb,by simp [tagExpr,he]⟩⟩

theorem Resolved.noCapture (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ k (.var x)) : x ∉ δ.hidden := by
  intro hx
  obtain ⟨hc,_,hr⟩ := h.reads site
  cases hr with
  | «variable» hl _ => exact hc.not_captured hx hl
  | constant _ he _ =>
    have hm := (constant_unique hc.table he).1
    exact (List.nodup_append.mp hc.names).2.2 x
      (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))) x
      (List.mem_map.mpr ⟨_,hm,rfl⟩) rfl

variable [DecidableEq D.Value] {vs : List D.Value} {v : D.Value}

theorem write_other (V : VEnv D) (vs : List D.Value) (hne : x ∉ xs) :
    VEnv.get (VEnv.setMany V xs vs) x = VEnv.get V x := by
  induction xs generalizing V vs with
  | nil => rfl
  | cons y ys ih =>
    cases vs with
    | nil => simp [VEnv.setMany]
    | cons w ws =>
      simp only [List.mem_cons,not_or] at hne
      change VEnv.get (VEnv.setMany (VEnv.set V y w) ys ws) x = _
      rw [ih _ _ hne.2,venv_get_set_ne hne.1]

theorem write_same (hd : xs.Nodup) (hx : x ∈ V.map Prod.fst)
    (hm : (x,v) ∈ xs.zip vs) :
    VEnv.get (VEnv.setMany V xs vs) x = some v := by
  induction xs generalizing V vs with
  | nil => contradiction
  | cons y ys ih =>
    cases vs with
    | nil => simp at hm
    | cons w ws =>
      rw [List.nodup_cons] at hd
      rw [List.zip_cons_cons,List.mem_cons] at hm
      change VEnv.get (VEnv.setMany (VEnv.set V y w) ys ws) x = _
      rcases hm with he|ht
      · cases he
        rw [write_other _ _ hd.1]
        obtain ⟨_,_,hr⟩ := local_found hx
        exact venv_get_set_same hr
      · exact ih hd.2 (by rw [venv_set_names];exact hx) ht

theorem Resolved.writes (h : Resolved cs vars a b)
    (site : Site ((Ctx.root cs vars).enter a) a δ (.assign xs e))
    (live : V.map Prod.fst = δ.vars)
    (len : xs.length = vs.length) :
    (VEnv.setMany V xs vs).map Prod.fst = δ.vars ∧
    (∀ x ∈ xs, x ≠ "vk" ∧ x ≠ "quotientEvaluator" ∧ x ∉ δ.constants.map Prod.fst ∧ ∃! v, (x,v) ∈ V) ∧
    (∀ x ∈ xs, ∃ y, (x,y) ∈ xs.zip vs ∧ VEnv.get (VEnv.setMany V xs vs) x = some y) ∧
    (∀ y ∉ xs, VEnv.get (VEnv.setMany V xs vs) y = VEnv.get V y) := by
  obtain ⟨hc,_,hl⟩ := h.sites site
  cases hl with
  | assign ht _ =>
    refine ⟨(venv_setMany_names _ _ _).trans live,?_,?_,fun _ hn => write_other _ _ hn⟩
    · intro x hx
      obtain ⟨hm,hn⟩ := ht.2.2 x hx
      have hvn := hc.locals
      rw [← live] at hvn
      obtain ⟨_,hv,_⟩ := local_found (live.symm ▸ hm : x ∈ V.map Prod.fst)
      exact ⟨hn.1,hn.2,hc.local_not_constant hm,unique_binding hvn hv⟩
    · intro x hx
      obtain ⟨y,hy⟩ := zip_left hx len
      exact ⟨y,hy,write_same ht.2.1 (live.symm ▸ (ht.2.2 x hx).1) hy⟩

#assert_axioms Resolved.identifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.noCapture [propext, Classical.choice, Quot.sound] native []
#assert_axioms write_other [propext] native []
#assert_axioms write_same [propext, Quot.sound] native []
#assert_axioms Resolved.writes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

