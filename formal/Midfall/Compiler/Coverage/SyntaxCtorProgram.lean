import Midfall.Compiler.Coverage.SyntaxCtorProbes

/-! The complete constructor passes memory analysis, including dynamic-width clearing. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Constructor
open Direct (num word)
variable {l : Constructor.Layout}

theorem probe_length (l : Constructor.Layout) : (Probe.wide.code l).length = 3 := rfl

theorem wide_ok (hl : l.Fits) :
    Runs key boundary fs vars h (wide l) (Keep (ready l)) (l.words+48) := by
  rw [wide,List.append_assoc,List.cons_append,List.cons_append,List.nil_append]
  apply Exec.thenKeep ((Exec.fixed (Atom.num l.wide (n := 2) (by decide))).cost (by omega))
  intro k
  apply Exec.thenKeep ((wide_clear hl).cost (by omega))
  intro m
  exact (wide_run hl).keeping (fun _ => identity_run) (by omega)
    (by rw [probe_length]; omega)

theorem code_ok (hl : l.Fits) (hn : l.words + 180 ≤ n) :
    analyze none boundary n [] (program l) = true := by
  rw [analyze,Ctor.hoist,split]
  have hw : Runs none boundary [[]] [] [] (frontHalf ++ wide l) (Keep (ready l)) n :=
    Runs.keeping (ys := vars) fixed (fun _ => wide_ok hl) (by omega)
      (by have := frontHalf_length; omega)
  exact (hw n le_rfl).ok

#assert_axioms probe_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms code_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
