import Midfall.Compiler.Coverage.Flow.PcsSimNames

/-! Named vector registers and an exact pointwise assignment invariant. -/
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


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

open PcsText (stem stems)
variable {fn gn : Nat → Reading} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term} {α : Type}
    {src dst : List α} {val : α}

theorem names_ext (h : ∀ i < n, fn i = gn i) :
    names x fn n = names x gn n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [names,names,h n (Nat.lt_succ_self _),ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))]

def fields (x : String) (ts : List Vm.Term) :=
  names x (fun i => .field (ts[i]?.getD (.lit 0))) ts.length

theorem fields_length (x : String) (ts : List Vm.Term) : (fields x ts).length = ts.length :=
  names_length ..

theorem fields_get (hx : x ∈ stems) (hv : as₀[i]? = some a₀) :
    get (numbered x i) (fields x as₀ ++ ls) = some (.field a₀) := by
  rw [fields,names_get hx (List.getElem?_eq_some_iff.mp hv).choose,hv]
  rfl

theorem fields_set (hx : x ∈ stems) (hi : i < as₀.length) :
    set (numbered x i) (.field a₀) (fields x as₀ ++ ls) =
      some (fields x (as₀.set i a₀) ++ ls) := by
  rw [fields,fields,List.length_set]
  refine names_set hx hi ?_ ?_
  · rw [List.getElem?_set_self hi]; rfl
  · intro j _ hj; rw [List.getElem?_set_ne (Ne.symm hj)]

theorem fields_push (x : String) (as₀ : List Vm.Term) (a₀ : Vm.Term) :
    fields x (as₀ ++ [a₀]) = (numbered x as₀.length,.field a₀) :: fields x as₀ := by
  rw [fields,fields,List.length_append,List.length_singleton,names,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,
    Option.getD_some]
  congr 1
  exact names_ext (fun _ hi => by rw [List.getElem?_append_left hi])

def mixed (src dst : List α) (i : Nat) := dst.take i ++ src.drop i

theorem mixed_zero : mixed src dst 0 = src := by simp [mixed]

theorem mixed_end (he : dst.length = src.length) :
    mixed src dst src.length = dst := by simp [mixed,← he]

theorem mixed_at (hi : i < dst.length) : (mixed src dst i)[i]? = src[i]? := by
  rw [mixed,List.getElem?_append_right (by simp),List.length_take,min_eq_left hi.le,
    Nat.sub_self,List.getElem?_drop,Nat.add_zero]

theorem mixed_set (hv : dst[i]? = some val) (hi : i < src.length) :
    (mixed src dst i).set i val = mixed src dst (i+1) := by
  obtain ⟨hd,rfl⟩ := List.getElem?_eq_some_iff.mp hv
  rw [mixed,mixed,List.set_append_right _ _ (by simp),List.length_take,min_eq_left hd.le,
    Nat.sub_self,List.drop_eq_getElem_cons hi,List.set_cons_zero,List.take_succ_eq_append_getElem hd,
    List.append_assoc,List.singleton_append]

#assert_axioms fields_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms mixed_set [propext] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
