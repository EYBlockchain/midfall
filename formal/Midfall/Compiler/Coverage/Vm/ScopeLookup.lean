import Midfall.Compiler.Coverage.Vm.ScopeAtlas

/-! Resolve every function against the same hoisted prototype list, with the exact argument and return counts. -/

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

theorem resolves {sig : Signature} (hm : (w,sig) ∈ table n k st) :
    (table n k st).lookup w = some sig := by
  obtain ⟨front,back,he⟩ := List.append_of_mem hm
  refine List.lookup_eq_some_iff.mpr ⟨_,_,he,?_⟩
  have hn := (table_free n k st).2.1
  rw [he,List.map_append,List.map_cons,List.nodup_append] at hn
  intro p hp
  exact bne_iff_ne.mpr (Ne.symm (hn.2.2 _ (List.mem_map_of_mem hp) _ List.mem_cons_self))

theorem resolve_clear (n : Nat) (k : Bool) (st : Stats) :
    (table n k st).lookup "qo_clear" = some (2,0) := by
  apply resolves
  simp [table,helperSigs]

theorem resolve_pow (n : Nat) (k : Bool) (h : 0 < st.powers) :
    (table n k st).lookup "qo_pow5" = some (1,1) := by
  apply resolves
  simp [table,helperSigs,h]

theorem resolve_sum (n : Nat) (k : Bool) (h : 0 < st.dots) :
    (table n k st).lookup "qo_sum_exprs" = some (3,1) := by
  apply resolves
  simp [table,helperSigs,h]

theorem resolve_conv (n : Nat) (st : Stats) :
    (table n true st).lookup "qc_conv" = some (4,1) := by
  apply resolves
  simp [table,helperSigs]

theorem resolve_prod (n : Nat) (hs : 0 < st.tables) :
    (table n false st).lookup "qo_pair_wise_prod" = some (5,0) := by
  apply resolves
  simp [table,helperSigs,hs]

theorem resolve_args (n : Nat) (k : Bool) (st : Stats) :
    (table n k st).lookup "qo_arguments" = some (0,0) := by
  apply resolves
  exact List.mem_append_right _ List.mem_cons_self

theorem resolve_gate (k : Bool) (st : Stats) (hi : i < n) :
    (table n k st).lookup (identityName i) = some (if k then 1 else 0,0) := by
  apply resolves
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := entry k) (List.mem_range.mpr hi)))

theorem vars_fresh (h : xs ⊆ locals) (hd : xs.Nodup) (he : ∀ x ∈ xs, x ∉ vs)
    (hv : γ.vars = vs) (hh : γ.hidden = main.used) (hf : γ.functions = table n k st)
    (hc : γ.constants = []) : Free γ xs := by
  refine ⟨locals_fresh.1.1.sub h,hd,?_⟩
  intro x hx
  obtain ⟨hn,hu⟩ := locals_fresh.1.2.2 x (h hx)
  refine ⟨hn,?_⟩
  rw [Ctx.used,hv,hh,hf,hc]
  simp only [List.mem_append,List.map_nil,List.not_mem_nil,or_false,not_or]
  exact ⟨⟨he x hx,hu⟩,table_disjoint (h hx)⟩

#assert_axioms resolves [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_pow [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_conv [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_prod [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_args [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve_gate [propext, Classical.choice, Quot.sound] native []
#assert_axioms vars_fresh [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
