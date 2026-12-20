import Midfall.Compiler.Coverage.SyntaxWeightsStep

/-! Both complete denominator and weight sweeps preserve the copied key. -/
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


theorem sweep_run (hw : Valid cell W) (hs : Saved cell h)
    (hx : get xs "x" = some xx) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Exec key boundary fs (row W second root xs 0) h
      (sweep W (rowExpr second))
      (fun ys k => ys = row W second root xs W.count ∧ Saved cell k) (64+W.count+2) := by
  obtain ⟨hl,hu⟩ := hw.read (i := 192) le_rfl
  apply Exec.loop (localPost := AtRow cell W second root xs W.count)
    (after := Exact (rowVars W second root (read key h W.first) xs 0) h)
  · exact ((Exec.introOne (Atom.wordLoad (n := 2) (d := 8) (.num W.first (by decide)) hl hu
      (by decide) (by decide))).one (by decide)).cost (by omega)
  · rintro _ k ⟨rfl,hk⟩
    subst k
    apply Iter.walk (AtRow cell W second root xs) (AtRow cell W second root xs)
    · rintro i hi _ m ⟨⟨y,rfl⟩,_⟩
      have hc := row_compare (gp := y) (xs := xs) (fs := []::fs) (h := m)
        (key := key) (root := root) (second := second) hw hi.le
      rw [ite_eq_left hi] at hc
      exact ⟨1,hc.cost (by decide),by decide⟩
    · rintro i hi _ m ⟨⟨y,rfl⟩,hm⟩
      apply Exec.weaken (row_step hw hi hx hr) _ le_rfl
      rintro _ _ ⟨rfl,rfl⟩
      exact ⟨⟨.unknown,rfl⟩,hm.forget (hw.slot hi.le).2.2⟩
    · rintro i _ _ m ⟨⟨y,rfl⟩,hm⟩
      apply Exec.weaken row_next _ le_rfl
      rintro _ _ ⟨rfl,rfl⟩
      exact ⟨⟨y,rfl⟩,hm⟩
    · rintro _ m ⟨⟨y,rfl⟩,hm⟩
      have hc := row_compare (gp := y) (xs := xs) (fs := []::fs) (h := m)
        (key := key) (root := root) (second := second) hw le_rfl
      rw [ite_eq_right (lt_irrefl _)] at hc
      exact ⟨hc.cost (by decide),⟨y,rfl⟩,hm⟩
    · exact ⟨⟨_,rfl⟩,hs⟩
  · rintro _ _ ⟨⟨y,rfl⟩,hy⟩
    refine ⟨?_,hy⟩
    simp [restore,rowVars,row]

#assert_axioms sweep_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
