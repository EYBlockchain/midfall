import Midfall.Compiler.Coverage.Vm.LiteralRun

/-! The checker succeeds on every typed Direct family. The decoded body is the actual rendered source, with no assumptions on the constant table. -/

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


theorem Path.verified (h : Path L B) {b : Build} (hl : b.layout = L)
    (hs : Direct.Structured.Supported b B O)
    (ht : ∀ X ∈ O.terms.toList, Good B 400 X)
    (table : Source.Table) (hd : 403 ≤ d) :
    Direct.Structured.verify d table b ((Callback.weighted L O.terms.toList).map Write.emit)
      B O = true := by
  subst L
  apply (Direct.Structured.verify_iff ..).mpr
  have hn : O.terms.toList.length ≤ b.layout.count := by
    rw [Array.length_toList,hs.2.1]
    omega
  let fs := (Callback.weighted b.layout O.terms.toList).map Write.emit
  obtain ⟨ws,hw,he,hr⟩ := h.run_ok ht hn table
    (d := d + fs.length) (by simp only [fs,List.length_map,Callback.weighted_length]; omega)
  exact ⟨ws,hs,hr,hw,Formal.complete he⟩

open Writes (Suitable)
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

theorem direct {v : Key} {δ : FrR} {f : Vm.Frame} (h : Image l B u')
    (hb : Direct.Structured.bindings v δ l = some B)
    (ht : Qvm.Stream v f u'.gs) (hc : l.sortedSimple = Qvm.columns v)
    (hs : Suitable l B O)
    (hn : u'.layout.count = u'.gs.length + O.terms.size)
    (he : u'.families.lines = (Callback.weighted u'.layout O.terms.toList).map Write.text)
    (table : Source.Table) (hd : 403 ≤ d) :
    ∃ fs, Direct.parse u' = some fs ∧ Direct.Structured.verify d table u' fs B O = true :=
  ⟨_,(h.parsed hb ht hc hs hn he).parse,
    (Path.of_image h).verified rfl (h.supported hb ht hc hs hn) hs.terms table hd⟩

#assert_axioms Path.verified [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
