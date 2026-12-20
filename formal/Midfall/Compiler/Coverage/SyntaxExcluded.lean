import Midfall.Generator.ConstText
import Midfall.Compiler.Coverage.SyntaxProof

/-! Keep the Solidity fallback and contract names out of the emitted Yul token sequence. -/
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

variable {d n : Nat}

open Scope.Grammar (body statement expression arguments names assign braces)
variable {e : E} {f : String} {k : Nat}

def Reserved (x : String) := x = "fallback" ∨ x = "Halo2QuotientEvaluator"

theorem Reserved.number (h : Reserved x) (n : Nat) : x ≠ toString n := by
  intro e
  have hc := Midfall.Generator.ConstText.toString_chars n
  rw [← e] at hc
  rcases h with rfl | rfl
  · exact Bool.false_ne_true (hc 'f' (by decide +kernel))
  · exact Bool.false_ne_true (hc 'H' (by decide +kernel))

theorem Reserved.builtin (h : Reserved x) (op : YulSemantics.EVM.Op) : x ≠ opName op := by
  rcases h with rfl | rfl <;> cases op <;> decide +kernel

theorem Reserved.literal (h : Reserved x) {l : YulSemantics.Literal} (ok : LiteralOK l) :
    x ≠ Scope.Grammar.literal l := by
  cases l with
  | number n => exact h.number n
  | bool b => rcases h with rfl | rfl <;> cases b <;> decide +kernel
  | string s => contradiction

theorem Reserved.names (h : Reserved x) (hs : x ∉ xs) : x ∉ Scope.Grammar.names xs := by
  unfold Scope.Grammar.names
  induction xs with
  | nil => exact hs
  | cons y ys ih =>
    cases ys with
    | nil => exact hs
    | cons z zs =>
      change x ∉ y :: "," :: (z::zs).intersperse ","
      have he : x ≠ "," := by rcases h with rfl | rfl <;> decide
      rw [List.mem_cons,not_or] at hs
      simpa only [List.mem_cons,not_or] using And.intro hs.1 (And.intro he (ih hs.2))

theorem Reserved.braces (h : Reserved x) (hs : x ∉ xs) : x ∉ Scope.Grammar.braces xs := by
  rcases h with rfl | rfl <;> simp [Scope.Grammar.braces,hs]

structure Kept (x : String) (γ : Ctx) : Prop where
  hidden : x ∈ γ.hidden
  absent : x ∉ γ.vars
  unused : x ∉ γ.functions.map Prod.fst

theorem Kept.free (h : Kept x γ) (hf : Free γ xs) : x ∉ xs := by
  intro hx
  have hu := (hf.2.2 x hx).2
  simp [Ctx.used,h.hidden] at hu

theorem Kept.targets (h : Kept x γ) (ht : γ.Targets xs) : x ∉ xs :=
  fun hx => h.absent (ht.2.2 x hx).1

theorem Kept.call {sig : Signature} (h : Kept x γ)
    (hf : γ.functions.lookup f = some sig) : x ≠ f := by
  obtain ⟨l,r,e,_⟩ := List.lookup_eq_some_iff.mp hf
  intro eq
  exact h.unused (List.mem_map.mpr ⟨(f,sig),by rw [e]; exact List.mem_append_right _ List.mem_cons_self,
    eq.symm⟩)

theorem Kept.enter (h : Kept x γ) (hf : Free γ ((prototypes b).map Prod.fst)) :
    Kept x (γ.enter b) := by
  refine ⟨h.hidden,h.absent,?_⟩
  simp only [Ctx.enter,List.map_append,List.mem_append,not_or]
  exact ⟨h.free hf,h.unused⟩

theorem Kept.loop (h : Kept x γ) (i j : Bool) : Kept x (γ.loop i j) :=
  ⟨h.hidden,h.absent,h.unused⟩

theorem Kept.fn (h : Kept x γ) (hf : Free γ (xs ++ ys)) : Kept x (γ.fn xs ys) :=
  ⟨List.mem_append_right _ h.hidden,h.free hf,h.unused⟩

theorem Kept.after (h : Kept x γ) (hs : x ∉ boundOf s) : Kept x (γ.after s) := by
  cases s <;> try exact h
  case letDecl xs _ =>
    refine ⟨h.hidden,?_,h.unused⟩
    simp only [Ctx.after,List.mem_append,not_or]
    exact ⟨hs,h.absent⟩

theorem Reserved.args (h : Reserved x) {es : List E}
    (ha : ∀ e ∈ es, x ∉ expression e) : x ∉ arguments es := by
  induction es with
  | nil => exact List.not_mem_nil
  | cons e es ih =>
    have hn := ha e List.mem_cons_self
    have ht := ih (fun e' hs => ha e' (List.mem_cons_of_mem e hs))
    have he : x ≠ "," := by rcases h with rfl | rfl <;> decide
    rw [arguments,List.mem_append,not_or]
    refine ⟨hn,?_⟩
    split
    · exact List.not_mem_nil
    · rw [List.mem_cons,not_or]; exact ⟨he,ht⟩

theorem Reserved.expr (h : Reserved x) (ha : x ∉ a) (hg : Kept x γ)
    (he : expr d a γ k e = true) : x ∉ expression e := by
  induction d generalizing k e with
  | zero => cases he
  | succ d ih =>
    cases e with
    | lit l =>
      rw [Typing.expr,decide_eq_true_eq] at he
      exact fun hm => h.literal he.2 (List.mem_singleton.mp hm)
    | var y =>
      rw [Typing.expr,decide_eq_true_eq] at he
      intro hm
      have eq : x = y := List.mem_singleton.mp hm
      subst y
      exact he.2.elim hg.absent (fun hz => ha hz.2)
    | builtin op es =>
      rw [Typing.expr,Bool.and_eq_true,List.all_eq_true] at he
      have hk := h.args (es := es) (fun e' hs => ih (he.2 e' hs))
      have hb := h.builtin op
      rcases h with rfl | rfl <;> simp [expression,hk,hb]
    | call f es =>
      rw [Typing.expr,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
      have hk := h.args (es := es) (fun e' hs => ih (he.2 e' hs))
      have hf := hg.call he.1.2
      rcases h with rfl | rfl <;> simp [expression,hk,hf]

#assert_axioms Reserved.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Kept.free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Kept.enter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Kept.after [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
