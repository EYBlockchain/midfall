import Midfall.Compiler.Coverage.SyntaxWeightsBranch

/-! Compute the common Lagrange factor and restore the sweep cursor. -/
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


def baseVars (W : Weights.Config) (xx xn root flag : Value)
    (xs : Vars) (second : Bool) (i : Nat) :=
  row W second root (values W xx xn (outer xs flag)) i

def Middle (cell : Cell) (W : Weights.Config) (xx xn root : Value)
    (xs : Vars) (i : Nat) (ys : Vars) (k : Heap) : Prop :=
  (∃ zs bad, ys = baseVars W xx xn root bad zs true i ∧ Active zs ∧ keys zs = keys xs) ∧ Saved cell k

theorem minus_one (ha : Active xs) :
    Atom key boundary fs (baseVars W xx xn root flag xs false W.count) h
      (.builtin .addmod [.var "x_n",.builtin .sub [.var "r",num 1],.var "r"]) .unknown 32 :=
  Free.modular (n := 16) (.inr rfl) (Atom.var (v := xn) rfl (by decide)).free
    (Free.two (n := 2) rfl
      (Atom.var (v := .number Vm.Execution.modulus) (by exact ha.1) (by decide)).free
      (Atom.num 1 (by decide)).free (by decide) (by decide))
    (Atom.var (v := .number Vm.Execution.modulus) (by exact ha.1) (by decide)).free
    (by decide) (by decide)

theorem invert_run (hw : Valid cell W) (hb : Batch.Book fs) (hh : Saved cell h)
    (ha : Active xs) :
    Runs key boundary fs (baseVars W xx xn root flag xs false W.count) h W.invert
      (Middle cell W xx xn root xs 0) (W.count+232) := by
  obtain ⟨hl,hu,ha'⟩ := hw.slot (i := W.count) le_rfl
  obtain ⟨hl',hu'⟩ := hw.read (i := 96) (by decide)
  apply Exec.thenExact ((Exec.introOne (minus_one ha)).cost (by omega))
  apply Exec.thenExact (Exec.store (n := 2)
    (.var (v := .number (word W.stop)) rfl (by decide))
    (.var (v := .unknown) rfl (by decide)) hl hu (by decide) (by omega))
  apply Exec.cons ((conditional_run hw hb (hh.store ha' _) ha).cost (by omega))
  rintro _ _ ⟨⟨zs,bad,rfl,hz,hk⟩,hs⟩
  apply Exec.thenExact (Exec.setOne (Atom.num W.d (by omega)))
  apply Exec.thenExact (Exec.introOne (Free.modular (n := 12) (.inl rfl)
    (Atom.var (v := .unknown) rfl (by decide)).free
    (Atom.wordLoad (n := 2) (.num W.weight (by decide)) hl' hu' (by decide) (by decide)).free
    (Atom.var (v := .number Vm.Execution.modulus) (by exact hz.1) (by decide)).free
    (by decide) (by omega)))
  exact (Runs.nil ⟨⟨zs,bad,rfl,hz,hk⟩,hs⟩).cost (by omega)

#assert_axioms minus_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms invert_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
