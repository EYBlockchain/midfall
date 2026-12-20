import Midfall.Compiler.Coverage.Vm.RuntimeCallbacks

/-! A symbolic Horner invariant relates the machine’s lazy selector cells to the exact dense verifier stream, retaining zero powers and selectors that are never touched. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering.GenAst (yop ylit yvar ylet yset yfor yblock yif yexpr qvmLoopPre)
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM (b2w)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies}
  {block pre post : Source.Body} {ix j ix' j' : Nat} {vy top top' : Value}
  {op : Vm.Execution.Arithmetic} {ops : List Arithmetic.Op}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {flag flag' : Bool} {ns es : Locals}
  {dep dep' : Nat} {D : Code}

variable {stk stk' : List Formal.Algebra} {A : Nat → Formal.Algebra}
  {ws : Cells} {k₀ : Nat} {op₀ : Arithmetic.Op}

open Qvm.Emit (bytes Octets bytes_append)
open Midfall.Generator.PlanNew (usedHas)
variable {ops' : List Arithmetic.Op}

variable {M M' : Formal.Algebra} {A' : Nat → Formal.Algebra}

open Fold (Bucket validGaps gapFor)
open Midfall.Generator (QuotientIdentity)
variable {terms : List Vm.Term} {ls : List Bucket} {gs : List (Option Nat)}
  {key gap : Nat} {bk : Bucket} {row : Stream} {ids : List QuotientIdentity}

noncomputable def total (l : Vm.Plan) (b : Bucket) (r : Stream) :=
  form (horner b (witnessY l) r)

@[simp] theorem total_nil (l : Vm.Plan) (b : Bucket) : total l b [] = 0 :=
  Formal.scalar_zero

theorem total_one (l : Vm.Plan) (b : Bucket) (r : Stream) (a : Bucket) (v : Vm.Term) :
    total l b (r ++ [(a,v)]) = total l b r * batch l + if a = b then form v else 0 := by
  unfold total horner batch
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,
    Formal.form_plus,Formal.form_times]
  by_cases h : a = b <;> simp [h,form]

def mainRows (ts : List Vm.Term) : Stream := ts.map (fun x => (none,x))

theorem total_main (l : Vm.Plan) (r : Stream) (ts : List Vm.Term) :
    total l none (r ++ mainRows ts) = accumulate l (total l none r) ts := by
  induction ts generalizing r with
  | nil => simp [mainRows,accumulate]
  | cons x ts ih =>
    change total l none (r ++ (none,x) :: mainRows ts) = _
    rw [List.append_cons,ih,total_one,ite_eq_left rfl]
    rfl

def Pending (y actual seen : Formal.Algebra) (key tail : Nat)
    (ls : List Bucket) (gs : List (Option Nat)) : Prop :=
  ∃ age : Option Nat, validGaps key tail ls gs age = true ∧
    seen = actual * y ^ (age.getD 0) ∧ (age = none → actual = 0)

namespace Pending

theorem hit (h : Pending α β γ key n (some key :: ls) (some gap :: gs))
    (w : Formal.Algebra) :
    Pending α (β * α ^ gap + w) (γ * α + w) key n ls gs := by
  obtain ⟨a,h,rfl,hz⟩ := h
  rw [validGaps,ite_eq_left rfl,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq] at h
  refine ⟨some 0,h.2,?_,by simp⟩
  rw [h.1]
  cases a with
  | none => simp [hz rfl,gapFor]
  | some i => simp [gapFor,pow_succ,mul_assoc]

theorem miss {o : Option Nat} (h : Pending α β γ key n (bk :: ls) (o :: gs))
    (hne : bk ≠ some key) :
    Pending α β (γ * α) key n ls gs := by
  obtain ⟨a,h,rfl,hz⟩ := h
  rw [validGaps,ite_eq_right hne] at h
  refine ⟨_,h,?_⟩
  cases a with
  | none => simp [hz rfl]
  | some i => simp [pow_succ,mul_assoc]

theorem finish (h : Pending α β γ key n [] []) : γ = β * α ^ n := by
  obtain ⟨a,h,rfl,_⟩ := h
  rw [validGaps,decide_eq_true_eq] at h
  rw [h]

end Pending

def Tracks (l : Vm.Plan) (g : PlannedQuotient) (A : Nat → Formal.Algebra)
    (row : Stream) (labels : List Bucket) (gaps : List (Option Nat)) : Prop :=
  ∀ j k t, l.sortedSimple[j]? = some k → g.plan.selectorFold.tailExponents[j]? = some t →
    Pending (batch l) (A j) (total l (some k) row) k t labels gaps

namespace Tracks

theorem start (h : Qvm.Selector.Dense ids l.sortedSimple.length)
    (hn : l.sortedSimple.Nodup)
    (hg : g.plan.selectorFold = Qvm.Selector.plan ids l.sortedSimple.length) :
    Tracks l g (fun _ => 0) [] (Qvm.Selector.names l.sortedSimple ids)
      g.plan.selectorFold.gapsByIdentity := by
  intro j k t hk ht
  rw [hg] at ht ⊢
  refine ⟨none,h.valid_names hn (k,t) ?_,by simp,fun _ => rfl⟩
  apply List.mem_iff_getElem?.mpr
  obtain ⟨hk₀,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨ht₀,rfl⟩ := List.getElem?_eq_some_iff.mp ht
  exact ⟨j,List.getElem?_eq_some_iff.mpr
    ⟨by rw [List.length_zip]; exact lt_min hk₀ ht₀,List.getElem_zip⟩⟩

theorem main {o : Option Nat} (h : Tracks l g A row (none :: ls) (o :: gs)) (x : Vm.Term) :
    Tracks l g A (row ++ [(none,x)]) ls gs := by
  intro j k t hk ht
  rw [total_one,ite_eq_right (by simp),add_zero]
  exact (h j k t hk ht).miss (by simp)

theorem selector (h : Tracks l g A row (some key :: ls) (some gap :: gs))
    (hn : l.sortedSimple.Nodup) (hj : l.sortedSimple[j]? = some key) (x : Vm.Term) :
    Tracks l g (replace A j (A j * batch l ^ gap + form x)) (row ++ [(some key,x)]) ls gs := by
  intro i k t hk ht
  rw [total_one,replace]
  by_cases he : i = j
  · subst i
    obtain rfl := Option.some.inj (hk.symm.trans hj)
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact (h j _ t hk ht).hit _
  · have he' : some key ≠ some k := by
      intro h'
      have hj' : j < l.sortedSimple.length := (List.getElem?_eq_some_iff.mp hj).choose
      exact he ((hn.getElem?_inj hj').mp (hj.trans (h'.trans hk.symm))).symm
    rw [ite_eq_right he,ite_eq_right he',add_zero]
    exact (h i k t hk ht).miss he'

theorem many
    (h : Tracks l g A row (List.replicate terms.length none ++ ls)
      (List.replicate terms.length none ++ gs)) :
    Tracks l g A (row ++ mainRows terms) ls gs := by
  induction terms generalizing row with
  | nil => simpa [mainRows] using h
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append] at h
    change Tracks l g A (row ++ (none,x) :: mainRows xs) _ _
    rw [List.append_cons]
    exact ih (h.main x)

theorem finish (h : Tracks l g A row [] []) (hj : l.sortedSimple[j]? = some key)
    (ht : g.plan.selectorFold.tailExponents[j]? = some n) :
    total l (some key) row = A j * batch l ^ n := (h j key n hj ht).finish

end Tracks

#assert_axioms total_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.many [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tracks.finish [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

