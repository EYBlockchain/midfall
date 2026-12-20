import Midfall.Compiler.Coverage.SyntaxFrame

/-! Compose the opening spill guard, helper declarations and lexical local bindings for either constructor. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000


open GenAst Midfall.LoweringV2
variable {p : Decider.Shell.Pin} {cs : Table} {a xs ys : Names}
  {c : Bool} {extra : Prototypes} {b : Body} {γ : Ctx} {n off scratch : Nat}

def helpersAt (c : Bool) (off scratch : Nat) : Body :=
  if c then Carry.code off scratch else emitAccumulatorHelpers

def preamble (c : Bool) (n off scratch : Nat) : Body :=
  mainGuardBlock ++ Helpers.code n ++ helpersAt c off scratch ++ mainLocals

def active : Names := ["success","r"]

theorem preamble_decls (c : Bool) (n off scratch : Nat) :
    declared (preamble c n off scratch) = active := by cases c <;> kernel_rfl

theorem preamble_sig (c : Bool) (n off scratch : Nat) :
    prototypes (preamble c n off scratch) = sig c := by cases c <;> kernel_rfl

theorem preamble_ok (h : Supply common cs) (he : Optional extra) (p : Decider.Shell.Pin)
    (hn : n < 2^256) (hv : c = true →
      Supply carried cs ∧ off*32 < 2^256 ∧ scratch < 2^256) :
    Chunk (frame cs p c extra []) (preamble c n off scratch) := by
  have hs := bridge_start h he p c
  unfold preamble
  refine ((Chunk.append ((Chunk.of_seq hs (guard c)).append ?_) ?_)).append ?_
  · exact Chunk.of_seq hs (helpers c hn)
  · rw [after_none _ (by kernel_rfl)]
    cases c with
    | false => exact Chunk.of_seq hs permanent
    | true =>
      obtain ⟨hc,ho,hw⟩ := hv rfl
      exact Chunk.of_seq (bridge_start hc he p true) (validator ho hw)
  · rw [after_none _ (by cases c <;> kernel_rfl)]
    exact Chunk.of_seq hs (init c)

theorem Local.sub (h : Local ys) (hx : xs ⊆ ys) : Local xs :=
  List.all_eq_true.mpr (fun _ hz => h.mem (hx hz))

theorem func_mem (he : Optional extra) (c : Bool) {x : String} :
    x ∈ (funcs c extra).map Prod.fst →
      x ∈ base.map Prod.fst ∨ x ∈ acc.map Prod.fst ∨ x ∈ optional := by
  intro h
  have hu := (optional_sub he c).subset h
  change x ∈ (base ++ acc).map Prod.fst ++ optional at hu
  rw [List.map_append,List.append_assoc] at hu
  simpa only [List.mem_append] using hu

theorem bridge_main (h : Supply a cs) (p : Decider.Shell.Pin)
    (c : Bool) (he : Optional extra) (hx : xs ⊆ walked) :
    Bridge a main (frame cs p c extra (xs ++ active)) := by
  have hl : Local walked := by decide +kernel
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
    have hw : x ∈ xs → x ∈ walked := fun hz => hx hz
    have hf := func_mem he c (x := x)
    change x ∈ (active ++ ["vk"]) ++ (walked ++ ("quotientEvaluator" :: optional) ++
      acc.map Prod.fst) ++ base.map Prod.fst ++ [] 
    change x ∈ xs ++ active ++ Decider.Shell.locals p ++ [] ++
      (funcs c extra).map Prod.fst ++ cs.map Prod.fst at hu
    cases p <;> simp only [Decider.Shell.locals,List.mem_append,List.mem_cons,
      List.not_mem_nil] at hu ⊢ <;> tauto
  · intro f k hv
    exact fun_lookup (fun_lookup hv (accPart c)) extra

theorem typed_main (h : Supply a cs) (p : Decider.Shell.Pin)
    (c : Bool) (he : Optional extra) (hx : xs ⊆ walked)
    (hs : seq 63 a main b = true) : Chunk (frame cs p c extra (xs ++ active)) b :=
  Chunk.of_seq (bridge_main h p c he hx) hs

#assert_axioms preamble_decls [propext] native []
#assert_axioms preamble_sig [propext] native []
#assert_axioms preamble_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms bridge_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms typed_main [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
