import Midfall.Compiler.Coverage.Vm.LiteralInputs

/-! Literal native families execute in descending-power order. The proof follows the actual symbolic machine including its lexical and write histories and bounds its depth by 403 plus the number of stores. -/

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
open Direct.Structured (fields start power current sumTerms expected)
open Direct (Layout Build)
open Writes (Image Good)
variable {l : Vm.Plan} {u' : Build} {L : Layout} {ts : List Vm.Term}


namespace Path

theorem weighted (h : Path L B) (hi : Partial L B xs) (hx : Good B 400 X)
    (hk : k < L.count) :
    ∃ Y : Vm.Term, form Y = form (current L xs) + form (power k) * form X ∧
      Exec (literal L B) ⟨vs,xs⟩ (.stmt (Direct.addTo L none k (asTree X)).emit)
        ⟨vs,(L.state,Y) :: xs⟩ 403 := by
  have hb := h.bound
  unfold Layout.power at hb
  have h1 := (h.current_at xs).expr (s := ⟨vs,xs⟩) (by omega)
  have h2 := (hi.powers k hk).expr (s := ⟨vs,xs⟩) (by unfold Layout.power; omega)
  have h3 := Inputs.compute (s := ⟨vs,xs⟩) hi.inputs hx
  have ht := ((h2.mono (k := 400) (by decide)).times h3 (prime (by decide)))
  have h4 := (h1.mono (k := 401) (by decide)).plus ht (prime (by decide))
  exact h4.put (p := L.state) (by decide) h.aligned (by omega)

theorem stores (h : Path L B) (hi : Partial L B xs)
    (ht : ∀ X ∈ ts, Good B 400 X) (hn : ts.length ≤ L.count) :
    ∃ ys, Partial L B ys ∧
      form (current L ys) = form (current L xs) + form (sumTerms ts) ∧
      Exec (literal L B) ⟨vs,xs⟩ (.stmts ((Callback.weighted L ts).map Write.emit))
        ⟨vs,ys⟩ (403+ts.length) := by
  induction ts generalizing xs with
  | nil =>
    refine ⟨xs,hi,?_,Exec.nil.mono (by decide)⟩
    rw [sumTerms,form,Formal.scalar_zero,add_zero]
  | cons x ts ih =>
    rw [List.length_cons] at hn
    obtain ⟨Y,he,hj⟩ := h.weighted (vs := vs) hi (ht _ List.mem_cons_self) hn
    obtain ⟨ys,hs,hv,hr⟩ := ih (h.push hi Y)
      (fun X hx => ht X (List.mem_cons_of_mem _ hx)) (by omega)
    refine ⟨ys,hs,?_,?_⟩
    · have hc : current L ((L.state,Y) :: xs) = Y := by simp [current]
      rw [hv,hc,he,sumTerms,form,form,add_assoc]
    · rw [Callback.weighted,List.map_cons,List.length_cons]
      exact (hj.cons hr).mono (by omega)

theorem run_ok (h : Path L B) (ht : ∀ X ∈ ts, Good B 400 X)
    (hn : ts.length ≤ L.count) (table : Source.Table) (hd : 403+ts.length ≤ d) :
    ∃ ws : Cells, Direct.Structured.Writes L ws ∧
      form (current L ws) = form start + form (sumTerms ts) ∧
      run false d (fields L B) []
        (Direct.Structured.closedFamilies table ((Callback.weighted L ts).map Write.emit)) = some ws := by
  obtain ⟨ys,hs,hv,hr⟩ := h.stores (vs := []) h.initial ht hn
  refine ⟨ys,fun x hx => .inl (hs.history x hx),hv,?_⟩
  rw [Direct.Structured.closedFamilies,closed,run]
  have he := hr d hd
  rw [literal] at he
  rw [he]

end Path

#assert_axioms Path.weighted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.stores [propext, Classical.choice, Quot.sound] native []
#assert_axioms Path.run_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

