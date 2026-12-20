import Midfall.Compiler.Coverage.Vm.ScopeExpr

/-! Local rules for the non-declaring nested blocks of helpers, gates, initialization and cleanup. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Tuned.Lexical
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open YulSemantics.EVM
open Scope (Ctx Names S Prototypes Signature prototypes expressionAllowance)
open Backend
open Syntax.Typing
open Source (Body)
open Direct (Build Layout Write num)
open Optimized.Emit (Stats Generated identityName letOne assign plus mul load put add modulusAt
    eachWord zeroWords powerHelper sumHelper argumentDecl clear powers finish)
open Syntax.Access (OptimizerInput)

variable {db : Build} {k : Bool} {st : Stats} {g : Generated} {es : List Scope.E}
  {l : Vm.Plan} {D : Direct.Structured.Bindings} {O : Direct.Structured.Output}
  {fs pre tail code : Body} {s : S} {γ δ : Ctx} {φ : Prototypes} {op : YulSemantics.EVM.Op}
  {p q r n i j d m : Nat} {e x y z : Scope.E} {w u : String} {ps rs vs xs ys : Names}
  {rows : Direct.Gates} {row : Direct.Identity FrR} {label : Option Nat}

abbrev Step (d : Nat) (γ : Ctx) (s : S) := Syntax.Typing.line (region d []) [] γ s = true
abbrev Checked (d : Nat) (γ : Ctx) (b : Body) := seq d [] γ b = true

theorem Checked.cons (hs : Step d γ s) (ht : Checked d (γ.after s) tail) :
    Checked d γ (s :: tail) :=
  Bool.and_eq_true_iff.mpr ⟨hs,ht⟩

theorem Checked.one (hs : Step d γ s) : Checked d γ [s] :=
  Checked.cons hs rfl

theorem Checked.append (ha : Checked d γ pre) (hb : Checked d (γ.afterAll pre) tail) :
    Checked d γ (pre ++ tail) := by
  rw [Checked,seq_append,ha,hb]; rfl

theorem Checked.nested (hd : 1 ≤ d) (hp : prototypes code = [])
    (hb : Checked (d-1) γ code) : region d [] γ code = true := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [region_eq,hp]
    refine ⟨by simp [Free,Local],?_⟩
    rw [Ctx.enter,hp,List.nil_append]
    exact hb

theorem Step.block (hd : 1 ≤ d) (hp : prototypes code = [])
    (hb : Checked (d-1) γ code) : Step d γ (.block code) :=
  Checked.nested hd hp hb

theorem Step.fn (hi : γ.inInit = false) (hf : γ.functions.lookup w = some (ps.length,rs.length))
    (hfree : Free γ (ps ++ rs)) (hd : 1 ≤ d) (hp : prototypes code = [])
    (hb : Checked (d-1) (γ.fn ps rs) code) : Step d γ (.funDef w ps rs code) := by
  rw [Step,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hi,hf,hfree⟩,Checked.nested hd hp hb⟩

theorem Step.declare (hfree : Free γ [w]) (hx : expr expressionAllowance [] γ 1 x = true) :
    Step d γ (letOne w x) := by
  rw [Step,letOne,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by simp,hfree⟩,hx⟩

theorem Step.store (hp : expr (expressionAllowance-1) [] γ 1 x = true)
    (hy : expr (expressionAllowance-1) [] γ 1 y = true) :
    Step d γ (Optimized.Emit.put x y) :=
  typed_two rfl hp hy

theorem Step.call (hn : Name w) (hf : γ.functions.lookup w = some (es.length,0))
    (ha : ∀ a ∈ es, expr (expressionAllowance-1) [] γ 1 a = true) :
    Step d γ (.exprStmt (.call w es)) :=
  call_ok hn hf ha

theorem Step.loop (hd : 1 ≤ d) (hi : prototypes pre = [])
    (hp : prototypes tail = []) (hb : prototypes code = [])
    (hpre : Checked (d-1) (γ.loop false true) pre)
    (hcond : expr expressionAllowance [] (γ.afterAll pre) 1 e = true)
    (hpost : Checked (d-1) ((γ.afterAll pre).loop false) tail)
    (hbody : Checked (d-1) ((γ.afterAll pre).loop true) code) :
    Step d γ (.forLoop pre e tail code) := by
  simp only [Step,Syntax.Typing.line,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hi,Checked.nested hd hi hpre⟩,hcond⟩,Checked.nested hd hp hpost⟩,
    Checked.nested hd hb hbody⟩

theorem Step.modulus {L : Direct.Layout} (hf : Free γ ["qo_r"]) (hp : Writes.Word L.prime) :
    Step d γ (modulusAt L) :=
  Step.declare hf (load_val (by have := hp.2; omega) (by decide))

theorem fresh (hf : γ.functions = table n k st) (hv : γ.vars = vs)
    (hh : γ.hidden = main.used) (hc : γ.constants = [])
    (hx : xs ⊆ locals) (hd : xs.Nodup) (he : ∀ x ∈ xs, x ∉ vs) : Free γ xs :=
  vars_fresh hx hd he hv hh hf hc

#assert_axioms fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.nested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.fn [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.declare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.modulus [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
