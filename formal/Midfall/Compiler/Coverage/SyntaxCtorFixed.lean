import Midfall.Compiler.Coverage.SyntaxEngineFuel
import Midfall.Compiler.Constructor.Program

/-! The closed constructor prefix passes the permission analyzer at bounded fuel for any layout. -/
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
def frontHalf : Body :=
  let l : Constructor.Layout := ⟨4896,1⟩
  first ++ inverse l ++ addition l ++ scalar l ++ pairing l ++ [clear "scratch" 24]
def preview : Result Vars → Bool
  | some ⟨some (ys,_),none⟩ => decide (ys = [("scratch",.number 4096)])
  | some ⟨none,none⟩ => true
  | _ => false
theorem preview_ok : preview ((engine none boundary 128).stmts [[]] [] [] frontHalf) = true := by
  decide +kernel

def vars : Vars := [("scratch",.number 4096)]

theorem preview_result {o : Result Vars} (h : preview o = true) :
    Finishes o (fun ys _ => ys = vars) := by
  match o with
  | none => contradiction
  | some ⟨none,none⟩ => exact .inl rfl
  | some ⟨some (ys,m),none⟩ => exact .inr ⟨ys,m,rfl,of_decide_eq_true h⟩
  | some ⟨none,some _⟩ | some ⟨some _,some _⟩ => contradiction

theorem fixed : Runs none boundary [[]] [] [] frontHalf (fun ys _ => ys = vars) 128 :=
  by_run (preview_result preview_ok)

def wide (l : Constructor.Layout) : Body :=
  [.letDecl ["msm_scratch"] (some (num l.wide)),clear "msm_scratch" l.words] ++
    Probe.wide.code l ++ Probe.identity.code l

theorem split (l : Constructor.Layout) : program l = frontHalf ++ wide l := by
  rw [program,large,frontHalf,wide]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  kernel_rfl

theorem hoist (l : Constructor.Layout) : YulSemantics.hoist evm (program l) = [] :=
  by kernel_rfl

theorem frontHalf_length : frontHalf.length ≤ 128 := by decide +kernel

#assert_axioms preview_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms preview_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms split [propext, Classical.choice, Quot.sound] native []
#assert_axioms hoist [propext, Classical.choice, Quot.sound] native []
#assert_axioms frontHalf_length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
