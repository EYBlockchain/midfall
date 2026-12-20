import Midfall.Compiler.Coverage.SyntaxPrintChoice

/-! A binding derivation supplies the complete spelling invariant for
pretty-printed code including nested local functions and loop initializers. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Print

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us ws : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}

variable {γ : Ctx} {n : Nat} {lineItem : S} {a c : Body} {ps rs : Names}
  {csx : Cases} {opt : Option Body}

def Forms (a : Body) := ∀ s ∈ a, Form s

theorem Forms.doc (h : Forms a) : Doc a := by
  induction a with
  | nil => exact Doc.nil
  | cons s a ih =>
    exact Doc.cons (h _ List.mem_cons_self) (ih (fun t ht => h _ (List.mem_cons_of_mem s ht)))

theorem same_vars {δ : Ctx} (e : γ.vars = δ.vars) (a : Body) :
    (γ.afterAll a).vars = (δ.afterAll a).vars := by
  induction a generalizing γ δ with
  | nil => exact e
  | cons s a ih =>
    refine ih (γ := γ.after s) (δ := δ.after s) ?_
    cases s <;> simp [Ctx.after,e]

theorem Spelling.enter (h : Spelling γ) (hf : γ.Fresh ((prototypes a).map Prod.fst)) :
    Spelling (γ.enter a) := by
  refine ⟨h.constants,h.live,?_⟩
  rw [Ctx.enter,List.map_append]
  exact (fresh hf).append h.functions

theorem Spelling.loop (h : Spelling γ) (v w : Bool) : Spelling (γ.loop v w) :=
  ⟨h.constants,h.live,h.functions⟩

theorem Spelling.fn (h : Spelling γ) (hr : γ.Fresh (ps ++ rs)) : Spelling (γ.fn ps rs) :=
  ⟨h.constants,fresh hr,h.functions⟩

theorem Spelling.after (h : Spelling γ) (hx : γ.Fresh xs) (v : Option E) :
    Spelling (γ.after (.letDecl xs v)) :=
  ⟨h.constants,(fresh hx).append h.live,h.functions⟩

theorem Spelling.afterAll (h : Spelling γ) (hw : Words (γ.afterAll a).vars) :
    Spelling (γ.afterAll a) := by
  refine ⟨?_,hw,?_⟩
  · suffices e : (γ.afterAll a).constants = γ.constants by rw [e]; exact h.constants
    clear hw h
    induction a generalizing γ with
    | nil => rfl
    | cons s a ih =>
      change ((γ.after s).afterAll a).constants = _
      rw [ih]
      cases s <;> rfl
  · suffices e : (γ.afterAll a).functions = γ.functions by rw [e]; exact h.functions
    clear hw h
    induction a generalizing γ with
    | nil => rfl
    | cons s a ih =>
      change ((γ.after s).afterAll a).functions = _
      rw [ih]
      cases s <;> rfl

theorem records (h : Region γ a b) :
    Spelling γ → Forms a ∧ Words (γ.afterAll a).vars := by
  refine Region.rec
    (motive_1 := fun γ s _ _ => Spelling γ → Form s ∧ Spelling (γ.after s))
    (motive_2 := fun γ xs _ _ => Spelling γ → Forms xs ∧ Words (γ.afterAll xs).vars)
    (motive_3 := fun γ xs _ _ => Spelling γ → Forms xs ∧ Words (γ.afterAll xs).vars)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro γ a b _ ih w
    exact ⟨Form.block (ih w).1.doc,w⟩
  · intro γ f ps rs a b _ hf hr _ ih w
    have hp := List.forall_mem_append.mp (fresh hr)
    exact ⟨Form.function (w.functions.lookup hf) hp.1 hp.2 (ih (w.fn hr)).1.doc,w⟩
  · intro γ xs _ hx w
    exact ⟨Form.declare (fresh hx),w.after hx _⟩
  · intro γ xs e t _ hx hr w
    exact ⟨Form.init (fresh hx) (from_read hr w),w.after hx _⟩
  · intro γ xs e t hx hr w
    exact ⟨Form.assign (fun _ hm => w.live _ (hx.2.2 _ hm).1) (from_read hr w),w⟩
  · intro γ e t a b hr _ ih w
    exact ⟨Form.cond (from_read hr w) (ih w).1.doc,w⟩
  · intro γ e t cs ds d f hr hl hn _ _ _ _ ih alt w
    refine ⟨Form.switch (from_read hr w) hl ?_ (alt w).1.doc,w⟩
    exact left_zip hn (fun p hp => (ih p hp w).1.doc)
  · intro γ i j e t p q a b _ _ hr _ _ hi hp ha w
    have hx := hi (w.loop false true)
    rw [same_vars (γ := γ.loop false true) (δ := γ) rfl i] at hx
    have ww := w.afterAll hx.2
    exact ⟨Form.loop hx.1.doc (from_read hr ww) (hp (ww.loop false false)).1.doc
      (ha (ww.loop true false)).1.doc,w⟩
  · intro γ e t hr w
    refine ⟨?_,w⟩
    intro i
    rw [ppStmt,statement]
    exact from_read hr w
  · intro γ _ w
    exact ⟨fun _ => word (by decide +kernel : Grammar.Word "break"),w⟩
  · intro γ _ w
    exact ⟨fun _ => word (by decide +kernel : Grammar.Word "continue"),w⟩
  · intro γ _ w
    exact ⟨fun _ => word (by decide +kernel : Grammar.Word "leave"),w⟩
  · intro γ w
    exact ⟨by simp [Forms],w.live⟩
  · intro γ s t a b _ _ ih rest w
    obtain ⟨hs,ww⟩ := ih w
    obtain ⟨ht,hv⟩ := rest ww
    exact ⟨List.forall_mem_cons.mpr ⟨hs,ht⟩,hv⟩
  · intro γ a b hf _ ih w
    have hx := ih (w.enter hf)
    rw [same_vars (γ := γ.enter a) (δ := γ) rfl a] at hx
    exact hx

theorem resolved (h : Region γ a b) (hs : Spelling γ) : Doc a := (records h hs).1.doc

theorem checked {cs : Table} (h : checkedInline cs xs a = true) : Doc a := by
  have hh := checkedInline_sound h
  apply resolved hh.derivation
  apply Spelling.root hh.table
  rcases hh.locals with rfl | rfl | rfl <;> decide +kernel

#assert_axioms Forms.doc [propext, Classical.choice, Quot.sound] native []
#assert_axioms records [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
