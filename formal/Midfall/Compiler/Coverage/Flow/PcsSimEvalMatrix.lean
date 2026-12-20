import Midfall.Compiler.Coverage.Flow.PcsSimEnumerate

/-! Prefix products for the x₁ linear combination, identified with the native opening matrix. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Evaluations

open Opening (weights powTerm)
open Vm.Execution (plus times)
open PcsProof (scalar vector combineRow content matrix evalAddr)
open PcsCode (evaluationName block3 foldAt seed persist staged stage advance cursor)
variable {es : List CommitmentEntry} {entry : CommitmentEntry} {wd : Generator.Word}
  {α β : Opening.Heap} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def row (l : Vm.Plan) (entry : CommitmentEntry) := entry.evals.map (scalar l)

theorem row_size : (row l entry).length = entry.evals.length := List.length_map _

theorem row_at (h : entry.evals[i]? = some wd) :
    (row l entry)[i]? = some (scalar l wd) := by rw [row,List.getElem?_map,h]; rfl

def prefixRows (l : Vm.Plan) (n m : Nat) (es : List CommitmentEntry) (i : Nat) :=
  ((((es.map content).map (vector l)).zip (weights 2 m)).take i).foldl combineRow
    (List.replicate n (.lit 0))

theorem at_weight {j : Nat} (hi : i < m) : (weights j m)[i]? = some (powTerm j i) := by
  rw [weights,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem successor (ha : es[i]? = some entry) (hi : i < m) :
    prefixRows l n m es (i+1) =
      combineRow (prefixRows l n m es i) (row l entry,powTerm 2 i) := by
  rw [prefixRows,prefixRows,List.take_add_one,List.foldl_append,List.zip,List.getElem?_zipWith,
    List.getElem?_map,List.getElem?_map,ha,at_weight hi]
  rfl

theorem length (hw : ∀ a ∈ es, a.evals.length = n) (hi : i ≤ es.length) (hm : es.length ≤ m) :
    (prefixRows l n m es i).length = n := by
  induction i with
  | zero => simp [prefixRows]
  | succ i ih =>
    have he := List.getElem?_eq_getElem (show i < es.length by omega)
    rw [successor he (by omega),combineRow,List.length_zipWith,ih (by omega),row_size,
      hw _ (List.getElem_mem _),min_self]

theorem combine_first (ts : List Vm.Term) :
    combineRow (List.replicate ts.length (.lit 0)) (ts,powTerm 2 0) = ts := by
  have h (x : Vm.Term) : plus (.lit 0) (times x (powTerm 2 0)) = x := by
    cases x <;> simp [powTerm,times,plus]
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    rw [combineRow,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,h]
    exact congrArg (x :: ·) ih

theorem first (hm : 0 < m) :
    prefixRows l entry.evals.length m (entry::es) 1 = row l entry := by
  rw [successor List.getElem?_cons_zero hm]
  convert combine_first (row l entry) using 2
  rw [row_size]
  rfl

theorem full :
    prefixRows l entry.evals.length m (entry::es) (entry::es).length =
      (matrix l (weights 2 m) ((entry::es).map content)).toList := by
  rw [prefixRows,List.take_of_length_le (by simp [List.length_zip])]
  simp only [matrix,List.toList_toArray,List.map_cons,List.head?_cons,Option.getD_some,
    vector,List.length_map,content]

#assert_axioms full [propext, Classical.choice, Quot.sound] native []
#assert_axioms successor [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
