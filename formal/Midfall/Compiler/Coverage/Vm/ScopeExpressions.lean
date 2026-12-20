import Midfall.Compiler.Coverage.Vm.ScopeLookup

/-! Expression rules for arithmetic and helper calls. Relative addresses in compact code use the declared temporary parameter. -/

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

theorem variable_ok (hw : w ∈ γ.vars) (hd : 1 ≤ d) :
    expr d [] γ 1 (.var w) = true := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expr,decide_eq_true_eq]
    exact ⟨rfl,.inl hw⟩

theorem call_ok (hn : Name w) (hf : γ.functions.lookup w = some (es.length,r))
    (ha : ∀ a ∈ es, expr d [] γ 1 a = true) :
    expr (d+1) [] γ r (.call w es) = true := by
  rw [expr,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨hn,hf⟩,ha⟩

theorem load_ok (ha : expr d [] γ 1 x = true) : expr (d+1) [] γ 1 (load x) = true := by
  rw [load,expr,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,Bool.and_eq_true_iff.mpr ⟨ha,rfl⟩⟩

theorem load_val (hp : p < 2^256) (hd : 2 ≤ d) :
    expr d [] γ 1 (load (num p)) = true := by
  cases d with
  | zero => contradiction
  | succ d => exact load_ok (typed_num [] γ hp (by omega))

theorem modular (ho : Scope.builtin op = some (3,1)) (hw : "qo_r" ∈ γ.vars)
    (hx : expr d [] γ 1 x = true) (hy : expr d [] γ 1 y = true) (hd : 1 ≤ d) :
    expr (d+1) [] γ 1 (.builtin op [x,y,.var "qo_r"]) = true := by
  rw [expr,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ho,Bool.and_eq_true_iff.mpr ⟨hx,Bool.and_eq_true_iff.mpr
    ⟨hy,Bool.and_eq_true_iff.mpr ⟨variable_ok hw hd,rfl⟩⟩⟩⟩

theorem pointer_ok (hp : Writes.Word p) (ht : db.layout.power db.layout.count < 2^256)
    (hw : k = true → "qc_temp" ∈ γ.vars) (hd : 2 ≤ d) :
    expr d [] γ 1 (pointer db k p) = true := by
  have h := hp.2
  cases k
  · exact typed_num [] γ (by omega) (by omega)
  cases d with
  | zero => contradiction
  | succ d =>
    have hv := hw rfl
    rw [pointer,ite_eq_left rfl,CompactDirect.address]
    split
    · exact variable_ok hv (by omega)
    split <;> exact typed_two rfl (variable_ok hv (by omega))
      (typed_num [] γ (by omega) (by omega))

theorem dot_ok (hs : 0 < st.dots) (hp : Writes.Word p) (hq : Writes.Word q)
    (hn : n ≤ 256) (hf : γ.functions = table m k st)
    (ht : db.layout.power db.layout.count < 2^256)
    (hw : k = true → "qc_temp" ∈ γ.vars) (hd : 3 ≤ d) :
    expr d [] γ 1 (sumCall db k p q n) = true := by
  cases d with
  | zero => contradiction
  | succ d =>
    refine call_ok (by decide +kernel) (by rw [hf]; exact resolve_sum m k hs) ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
    exact ⟨pointer_ok hp ht hw (by omega),pointer_ok hq ht hw (by omega),
      typed_num _ _ (by omega) (by omega)⟩

theorem conv_ok (hp : Writes.Word p) (hq : Writes.Word q) (hr : Writes.Word r)
    (hn : n ≤ 32) (hf : γ.functions = table m true st)
    (ht : db.layout.power db.layout.count < 2^256)
    (hw : "qc_temp" ∈ γ.vars) (hd : 3 ≤ d) :
    expr d [] γ 1 (matrix db p q r n) = true := by
  cases d with
  | zero => contradiction
  | succ d =>
    refine call_ok (by decide +kernel) (by rw [hf]; exact resolve_conv m st) ?_
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨pointer_ok hp ht (fun _ => hw) (by omega),pointer_ok hq ht (fun _ => hw) (by omega),
      pointer_ok hr ht (fun _ => hw) (by omega),typed_num _ _ (by omega) (by omega)⟩

#assert_axioms variable_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_val [propext, Classical.choice, Quot.sound] native []
#assert_axioms modular [propext, Classical.choice, Quot.sound] native []
#assert_axioms pointer_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms dot_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms conv_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
