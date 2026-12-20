import Midfall.Compiler.Coverage.SyntaxWeightsBody
import Midfall.Compiler.Coverage.SyntaxFailsRun

/-! The complete Lagrange fragment preserves scalar context and key data. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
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

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Weights.Config (omega first weight count stop zero limit publicStop start square squareTest
  squarePost squareBody sweep sweepInit sweepTest sweepBody sweepPost denomExpr weightExpr
  batchArgs conditional invert blind blindTest blindInit blindPost blindBody instanceInit
  instanceTest instancePost instanceBody evaluateInstance save failure)
open Keys (Active)
variable {cell : Cell} {W : Weights.Config} {gp xx xn root common flag suc base : Value}
  {cs : Source.Table} {zs : Vars}

variable {second : Bool}


theorem failure_run (hf : Fails key fs) (ha : Active xs) :
    Exec key boundary fs (outer xs flag) h
      (.cond (.builtin .iszero [.var "success"]) (failure cs))
      (Exact (outer xs flag) h) 32 := by
  obtain ⟨y,hy⟩ := get_of_key ha.2
  apply Exec.rejectPure (Free.one (n := 2) rfl (Atom.var (v := y) (by exact hy)
    (by decide)).free (by decide) (by decide))
  apply Exec.block (after := Stops) _ (fun _ _ h' => h')
  apply Exec.thenExact (hf.push.cond _ (Atom.var (v := flag) rfl (by decide)).free (by decide))
  exact hf.push.run _ (by decide)

theorem permissions (hw : Valid cell W) (hb : Batch.Book fs) (hf : Fails key fs)
    (hh : Saved cell h) (ha : Active xs) :
    Runs key boundary fs xs h (W.code cs)
      (fun ys k => Active ys ∧ Saved cell k) (W.count+308) := by
  apply Exec.thenExact (Exec.introOne (Atom.num 0 (by omega)))
  apply Exec.cons ((block_run hw hb.push hh ha).cost (by omega))
  rintro _ m ⟨⟨zs,bad,rfl,hz⟩,hs⟩
  apply Runs.cost (m := 33) _ (by omega)
  apply Exec.thenExact (failure_run hf hz)
  apply Runs.cost (m := 1) _ (by decide)
  apply Runs.nil
  exact ⟨⟨by exact hz.1,List.mem_cons_of_mem _ hz.2⟩,hs⟩

#assert_axioms failure_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms permissions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
