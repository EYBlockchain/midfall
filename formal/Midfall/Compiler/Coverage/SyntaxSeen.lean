import Midfall.Compiler.Coverage.SyntaxPreamble

/-! Partial transcript scopes hide only variables that can be bound in prior phases. -/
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


def seen (hs : Names) : Ctx :=
  ⟨[],base,["success","r","vk"],hs ++ ("quotientEvaluator" :: optional) ++
    acc.map Prod.fst,false,false,false⟩

def beforeLagrange := walked.take 10

theorem seen_main : seen walked = main := rfl

theorem lagrange_subset : beforeLagrange ⊆ walked := by decide +kernel

theorem lagrange_locals : Local beforeLagrange := by decide +kernel

theorem bridge_seen {extra : Prototypes} {hs : Names} (h : Supply a cs) (p : Decider.Shell.Pin)
    (c : Bool) (he : Optional extra) (hl : Local hs) (hx : xs ⊆ hs) :
    Bridge a (seen hs) (frame cs p c extra (xs ++ active)) := by
  have ha : Local active := by decide +kernel
  refine ⟨h,((hl.sub hx).append ha).append (locals_ok p),?_,?_,?_,rfl,rfl,rfl⟩
  · intro x hv
    change x ∈ active ++ ["vk"] at hv
    change x ∈ xs ++ active ++ Decider.Shell.locals p
    rcases List.mem_append.mp hv with hm | hm
    · exact List.mem_append_left _ (List.mem_append_right _ hm)
    · exact List.mem_append_right _ (by cases p <;> simp [Decider.Shell.locals] at hm ⊢ <;> tauto)
  · intro x ht hu
    have hn := h.disjoint x ht
    have hw : x ∈ xs → x ∈ hs := fun hz => hx hz
    have hf := func_mem he c (x := x)
    change x ∈ (active ++ ["vk"]) ++ (hs ++ ("quotientEvaluator" :: optional) ++
      acc.map Prod.fst) ++ base.map Prod.fst ++ []
    change x ∈ xs ++ active ++ Decider.Shell.locals p ++ [] ++
      (funcs c extra).map Prod.fst ++ cs.map Prod.fst at hu
    cases p <;> simp only [Decider.Shell.locals,List.mem_append,List.mem_cons,
      List.not_mem_nil] at hu ⊢ <;> tauto
  · intro f k hv
    exact fun_lookup (fun_lookup hv (accPart c)) extra

#assert_axioms bridge_seen [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
