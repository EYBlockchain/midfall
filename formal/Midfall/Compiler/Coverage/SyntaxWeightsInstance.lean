import Midfall.Compiler.Coverage.SyntaxWeightsBlind

/-! Memory analysis of the public instance loop for all instance counts. -/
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


def instanceVars (W : Weights.Config) (xs : Vars) (blade : Value) (i : Nat) (v : Value) : Vars :=
  [("instance_cptr_end",.number (word (W.instanceBase+32*W.n))),
   ("instance_cptr",.number (word (W.instanceBase+32*i))),("instance_eval",v),
   ("l_i_cptr",.number (word (W.d+32*(W.m+i)))),("l_blind",blade)] ++ xs

def evaluated (W : Weights.Config) (xs : Vars) (blade v : Value) : Vars :=
  [("instance_eval",v),("l_i_cptr",.number (word (W.d+32*(W.m+W.n)))),("l_blind",blade)] ++ xs

theorem instance_scan (hw : Valid cell W) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Iter key boundary fs (instanceVars W xs w 0 v) h instanceTest instancePost instanceBody
      (AtVal (instanceVars W xs w) h W.n) (48+W.n+1) := by
  have hn := hw.input
  apply scan
  · intro j hj a
    apply compare_index (p := W.instanceBase+32*j) (q := W.instanceBase+32*W.n)
      (Atom.var rfl (by decide)) (Atom.var rfl (by decide)) (by omega) hn
    omega
  · intro j hj a
    obtain ⟨hl,hu,_⟩ := hw.slot (i := W.m+j) (by unfold Weights.Config.count Weights.nodeCount; omega)
    apply Exec.block (after := Exact (instanceVars W xs w j .unknown) h)
    · exact (Exec.setOne (Free.modular (n := 16) (.inr rfl)
        (Atom.var (v := a) rfl (by decide)).free
        (Free.modular (n := 8) (.inl rfl)
          (Atom.wordLoad (n := 2) (.var rfl (by decide)) hl hu (by decide) (by decide)).free
          (Free.one (n := 2) rfl
            (Atom.var (v := .number (word (W.instanceBase+32*j))) rfl (by decide)).free
            (by decide) (by decide))
          (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
          (by decide) (by decide)).free
        (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
        (by decide) (by decide))).one (by decide)
    · rintro _ _ ⟨rfl,rfl⟩
      simp [Exact,restore,instanceVars]
  · intro j hj a
    apply Exec.block (after := Exact (instanceVars W xs w (j+1) a) h)
    · apply Exec.thenExact (Exec.setOne (Atom.plus (n := 2)
        (Atom.var (v := .number (word (W.instanceBase+32*j))) rfl (by decide))
        (.num 32 (by decide)) (by decide) (by decide)))
      apply Exec.thenExact (Exec.setOne (Atom.plus (n := 2)
        (Atom.var (v := .number (word (W.d+32*(W.m+j)))) rfl (by decide))
        (.num 32 (by decide)) (by decide) (by decide)))
      apply Runs.cost (m := 1) _ (by decide)
      apply Runs.nil
      unfold instanceVars
      rw [show W.d+32*(W.m+(j+1)) = W.d+32*(W.m+j)+32 by omega,
          show W.instanceBase+32*(j+1) = W.instanceBase+32*j+32 by omega]
      exact ⟨rfl,rfl⟩
    · rintro _ _ ⟨rfl,rfl⟩
      simp [Exact,restore,instanceVars]

theorem instance_run (hw : Valid cell W) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Runs key boundary fs (blinded W xs w) h W.evaluateInstance
      (AtVal (fun _ => evaluated W xs w) h 0) (W.n+56) := by
  apply Exec.thenExact (Exec.introOne (Atom.num 0 (by omega)))
  apply Exec.one _ (by omega)
  apply Exec.loop (after := Exact (instanceVars W xs w 0 (.number (word 0))) h)
    (localPost := AtVal (instanceVars W xs w) h W.n)
  · apply Runs.cost (m := 12) _ (by omega)
    apply Exec.thenExact (Exec.introOne (Atom.num W.instanceBase (by decide)))
    apply Exec.thenExact (Exec.introOne (Atom.plus (n := 2)
      (.var (v := .number (word W.instanceBase)) rfl (by decide))
      (.num (W.n*32) (by decide)) (by decide) (by decide)))
    apply Runs.cost (m := 1) _ (by decide)
    apply Runs.nil
    rw [Nat.mul_comm W.n 32]
    exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact (instance_scan hw hr).cost (by omega)
  · rintro _ _ ⟨⟨a,rfl⟩,rfl⟩
    refine ⟨⟨a,?_⟩,rfl⟩
    simp [restore,instanceVars,evaluated,blinded]

#assert_axioms instance_scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms instance_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
