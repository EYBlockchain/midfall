import Midfall.Compiler.Coverage.Flow.PcsSimIteration

/-! Counted loops use the real iteration count plus the size of one body, matching both checkers. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

theorem Exec.loop (ha : Seq ctx n s a t) (hr : Iter ctx n t e b c u) :
    Exec ctx (n+1) s (yfor a e b c) (s.pop u) := by
  refine ⟨rfl,?_,?_⟩
  · obtain ⟨as,has,ha'⟩ := ha.replay
    obtain ⟨gs,hgs,hr'⟩ := hr.replay
    refine ⟨as ++ gs,by change u.guards = _; rw [hgs,has,List.append_assoc],?_⟩
    intro w hw
    cases w with
    | zero => omega
    | succ w =>
      change Opening.start (Opening.execute ctx w) s.machine a e b c = _
      simp only [Opening.start,ha.simple,ite_true,ha' w (by omega),hr' w (by omega),
        Option.bind_eq_bind,Option.bind_some,State.pop_machine]
      rfl
  · intro amb xs h hs
    apply Access.Exec.loop (after := Holds amb.push t) (localPost := Holds amb.push u)
    · rw [noFuncs ha.simple]; exact ha.access hs.inner
    · rw [noFuncs ha.simple]; exact fun _ _ ht => hr.access ht
    · exact fun _ _ hu => hs.pop hu

def counter (s : State) (i : Nat) := s.push "i" (.known i)
def condition (n : Nat) := yop .lt [yvar "i",ylit n]
def tick : Body := [yset "i" (yop .add [yvar "i",ylit 1])]

theorem counter_read (s : State) (i : Nat) : get "i" (counter s i).vars = some (.known i) := rfl

theorem condition_read (hi : i < 2^256) (hn : n < 2^256) :
    Read ctx 0 (counter s i) (condition n) (.known (if i < n then 1 else 0)) :=
  Read.lt (by decide) (Read.local' (by decide) (counter_read s i))
    (Read.number (by decide) n) hi hn

theorem pop_counter (h : s.vars.length = t.vars.length) : s.pop (counter t i) = t := by
  simp only [State.pop,counter,State.push,List.length_cons,h,Nat.add_sub_cancel_left]
  rfl

theorem tick_exec : Exec ctx 259 (counter s i) (.block tick) (counter s (i+1)) := by
  have h : Exec ctx 257 (counter s i) (yset "i" (yop .add [yvar "i",ylit 1])) (counter s (i+1)) :=
    Exec.assign (ls := (counter s (i+1)).vars) (Read.add (by decide)
      (Read.local' (by decide) (counter_read s i)) (Read.number (by decide) 1)) rfl
  have he : (counter s i).pop (counter s (i+1)) = counter s (i+1) := by
    simp [State.pop,counter,State.push]
  rw [← he]
  exact (h.one (by decide)).block

def Walk (ctx : Context) (d : Nat) (inv : Nat → State) (b : Body) (i n : Nat) :=
  ∀ j, i ≤ j → j < n → ∃ t, Steps ctx d 320 (counter (inv j) j) b t ∧
    (counter (inv j) j).pop t = counter (inv (j+1)) j

theorem walk_iter {inv : Nat → State} (hn : n < 2^256) (hi : i ≤ n)
    (hb : Walk ctx d inv b i n) :
    Iter ctx (321 + count d b + (n-i)) (counter (inv i) i) (condition n) tick b
      (counter (inv n) n) := by
  generalize ht : n-i = left
  induction left generalizing i with
  | zero =>
    have h : i = n := by omega
    subst i
    have he := condition_read (ctx := ctx) (s := inv n) hn hn
    rw [ite_eq_right (Nat.lt_irrefl _)] at he
    exact (Iter.done he).cost (by omega)
  | succ left ih =>
    have h : i < n := by omega
    have he := condition_read (ctx := ctx) (s := inv i) (h.trans hn) hn
    rw [ite_eq_left h] at he
    obtain ⟨t,hb',heq⟩ := hb i (Nat.le_refl _) h
    have hbody := Seq.block hb'
    rw [heq] at hbody
    exact Iter.step (n := 321 + count d b + left) (by omega) he (hbody.cost (by omega)) (tick_exec.cost (by omega))
      (ih (i := i+1) (by omega) (fun j hj => hb j (by omega)) (by omega))

theorem Steps.walk {inv : Nat → State} (hn : n ≤ 2000) (hi : i ≤ n)
    (hl : (inv i).vars.length = (inv n).vars.length) (hb : Walk ctx d inv b i n) :
    Steps ctx (d+1) 2600 (inv i)
      [yfor [ylet "i" (ylit i)] (condition n) tick b] (inv n) := by
  have he := walk_iter (show n < 2^256 by omega) hi hb
  have ha : Seq ctx 258 (inv i) [ylet "i" (ylit i)] (counter (inv i) i) :=
    (Exec.init (Read.number (by decide) i)).one (by decide)
  have hg := Exec.loop (ha.cost (by omega)) he
  rw [pop_counter hl] at hg
  unfold Steps
  rw [Budget.singleton,yfor,Budget.inside]
  exact (hg.one (by omega)).cost (by omega)

#assert_axioms Steps.walk [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
