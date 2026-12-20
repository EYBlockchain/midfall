import Midfall.Compiler.Coverage.SyntaxWeightsScan

/-! Permission checks for the Lagrange blinding sum, including its empty loop. -/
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


def blindVars (W : Weights.Config) (xs : Vars) (i : Nat) (v : Value) : Vars :=
  [("l_i_cptr_end",.number (word W.zero)),("l_i_cptr",.number (word (W.d+32*(i+2)))),
   ("l_blind",v)] ++ xs

def blinded (W : Weights.Config) (xs : Vars) (v : Value) : Vars :=
  [("l_i_cptr",.number (word W.zero)),("l_blind",v)] ++ xs

theorem blind_scan (hw : Valid cell W) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Iter key boundary fs (blindVars W xs 0 v) h blindTest blindPost blindBody
      (AtVal (blindVars W xs) h (W.m-2)) (48+(W.m-2)+1) := by
  have hm := hw.m
  have hn : W.m ≤ W.count := by unfold Weights.Config.count Weights.nodeCount; omega
  apply scan
  · intro j hj a
    apply compare_index (p := W.d+32*(j+2)) (q := W.zero)
      (Atom.var rfl (by decide)) (Atom.var rfl (by decide))
    · have := hw.slot (i := j+2) (by omega)
      omega
    · have := hw.slot hn
      unfold zero
      omega
    · unfold zero
      omega
  · intro j hj a
    obtain ⟨hl,hu,_⟩ := hw.slot (i := j+2) (by omega)
    apply Exec.block (after := Exact (blindVars W xs j .unknown) h)
    · exact (Exec.setOne (Free.modular (n := 8) (.inr rfl)
        (Atom.var (v := a) rfl (by decide)).free
        (Atom.wordLoad (n := 2) (.var rfl (by decide)) hl hu (by decide) (by decide)).free
        (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
        (by decide) (by decide))).one (by decide)
    · rintro _ _ ⟨rfl,rfl⟩
      simp [Exact,restore,blindVars]
  · intro j hj a
    apply Exec.block (after := Exact (blindVars W xs (j+1) a) h)
    · apply Exec.thenExact (Exec.setOne (Atom.plus (n := 2)
        (Atom.var (v := .number (word (W.d+32*(j+2)))) rfl (by decide))
        (.num 32 (by decide)) (by decide) (by decide)))
      apply Runs.cost (m := 1) _ (by decide)
      apply Runs.nil
      unfold blindVars
      rw [show W.d+32*(j+1+2) = W.d+32*(j+2)+32 by omega]
      exact ⟨rfl,rfl⟩
    · rintro _ _ ⟨rfl,rfl⟩
      simp [Exact,restore,blindVars]

theorem blind_run (hw : Valid cell W) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Runs key boundary fs xs h W.blind (AtVal (fun _ => blinded W xs) h 0) (W.m+56) := by
  have hm := hw.m
  obtain ⟨hl,hu,_⟩ := hw.slot (i := 1) (by unfold Weights.Config.count Weights.nodeCount; omega)
  apply Exec.thenExact (Exec.introOne (Atom.wordLoad (n := 6)
    (Atom.plus (n := 2) (.num W.d (by decide)) (.num 32 (by decide)) (by decide) (by decide))
    hl hu (by decide) (by omega)))
  apply Exec.thenExact (Exec.introOne (Atom.plus (n := 2)
    (.num W.d (by decide)) (.num 64 (by decide)) (by decide) (by omega)))
  apply Exec.one _ (by omega)
  apply Exec.loop (after := Exact (blindVars W xs 0 (read key h (W.d+32))) h)
    (localPost := AtVal (blindVars W xs) h (W.m-2))
  · apply Runs.cost (m := 12) _ (by omega)
    apply Exec.thenExact (Exec.introOne (Atom.plus (n := 2)
      (.num W.d (by decide)) (.num (W.m*32) (by decide)) (by decide) (by decide)))
    apply Runs.cost (m := 1) _ (by decide)
    apply Runs.nil
    rw [Nat.mul_comm W.m 32]
    exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact (blind_scan hw hr).cost (by omega)
  · rintro _ _ ⟨⟨a,rfl⟩,rfl⟩
    refine ⟨⟨a,?_⟩,rfl⟩
    simp [restore,blindVars,blinded,zero,show W.m-2+2 = W.m by omega]

#assert_axioms blind_scan [propext, Classical.choice, Quot.sound] native []
#assert_axioms blind_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
