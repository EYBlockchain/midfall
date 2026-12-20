import Midfall.Compiler.Coverage.Vm.ScopeDynamicNames

/-! Exact arities for the optional helpers and ordered identity declarations. The indexed names cannot overlap helper arguments or loop temporaries. -/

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

open Syntax.Constants (Distinct)

def locals : Names :=
  ["qo_dst","qo_n","qo_i","qo_x","qo_out","qo_r","qo_x2","qo_coeffs","qo_vec",
   "qc_coeffs","qc_xs","qc_ys","qc_n","qc_out","qc_i","qc_x","qc_s","qc_j",
   "qc_k","qc_temp","qo_e","qo_y","qo_a","qc_base","qo_xs","qo_ys","qo_nx","qo_ny",
   "qo_j","qo_cell","qo_shift"]

def helperSigs (k : Bool) (st : Stats) : Prototypes :=
  [("qo_clear",2,0)] ++ (if 0 < st.powers then [("qo_pow5",1,1)] else []) ++
    (if 0 < st.dots then [("qo_sum_exprs",3,1)] else []) ++
    (if k then [("qc_conv",4,1)] else if 0 < st.tables then [("qo_pair_wise_prod",5,0)] else [])

def fixed : Names := ["qo_clear","qo_pow5","qo_sum_exprs","qc_conv","qo_pair_wise_prod","qo_arguments"]

def entry (k : Bool) (i : Nat) : String × Signature :=
  (identityName i,if k then 1 else 0,0)

def table (n : Nat) (k : Bool) (st : Stats) : Prototypes :=
  helperSigs k st ++ (List.range n).map (entry k) ++ [("qo_arguments",0,0)]

def atlas (n : Nat) (k : Bool) (st : Stats) : Ctx :=
  ⟨[],table n k st,[],main.used,false,false,false⟩

theorem fixed_sub (k : Bool) (st : Stats) :
    ((helperSigs k st).map Prod.fst ++ ["qo_arguments"]).Sublist fixed := by
  unfold helperSigs
  split <;> split <;> cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    first | decide +kernel | split <;> decide +kernel

theorem fixed_fresh : Free optimizerScope fixed := by decide +kernel

theorem locals_fresh : Free optimizerScope locals ∧ ∀ x ∈ locals, x ∉ fixed := by
  decide +kernel

theorem table_names (n : Nat) (k : Bool) (st : Stats) :
    ((table n k st).map Prod.fst).Perm
      (((helperSigs k st).map Prod.fst ++ ["qo_arguments"]) ++
        (List.range n).map identityName) := by
  simp only [table,List.map_append,List.map_map,Function.comp_def,entry,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem table_free (n : Nat) (k : Bool) (st : Stats) :
    Free optimizerScope ((table n k st).map Prod.fst) := by
  have hd : Distinct "qo_identity_" fixed := by decide +kernel
  have hp := table_names n k st
  have hs := fixed_sub k st
  have hx : ∀ x ∈ (table n k st).map Prod.fst,
      atom x = true ∧ Name x ∧ x ∉ optimizerScope.used := by
    intro x h
    rcases List.mem_append.mp (hp.mem_iff.mp h) with h|h
    · exact ⟨List.all_eq_true.mp fixed_fresh.1 x (hs.subset h),fixed_fresh.2.2 x (hs.subset h)⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨gate_atom i,gate_name i,gate_fresh i⟩
  refine ⟨List.all_eq_true.mpr (fun x h => (hx x h).1),hp.symm.nodup ?_,fun x h => (hx x h).2⟩
  refine List.nodup_append.mpr ⟨hs.nodup fixed_fresh.2.1,List.nodup_range.map Script.name_inj,?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact Ne.symm (hd.excludes (hs.subset hx) i)

theorem table_disjoint (hx : w ∈ locals) : w ∉ (table n k st).map Prod.fst := by
  have hd : Distinct "qo_identity_" locals := by decide +kernel
  intro h
  rcases List.mem_append.mp ((table_names n k st).mem_iff.mp h) with h|h
  · exact locals_fresh.2 w hx ((fixed_sub k st).subset h)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hd.excludes hx i rfl

theorem function_names (n : Nat) (k : Bool) (st : Stats) :
    (atlas n k st).functions.map Prod.fst ⊆ fixed ++ (List.range n).map identityName := by
  intro x hx
  rcases List.mem_append.mp ((table_names n k st).mem_iff.mp hx) with hx|hx
  · exact List.mem_append_left _ ((fixed_sub k st).subset hx)
  · exact List.mem_append_right _ hx

abbrev packedAtlas := atlas

#assert_axioms function_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed_sub [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed_fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms locals_fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms table_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms table_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms table_disjoint [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
