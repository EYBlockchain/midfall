import Midfall.Compiler.Coverage.Flow.PcsSimLocals

/-! Paired execution composes over arbitrary statement lists with explicit fuel accounting. -/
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

def Replay (ctx : Context) (n : Nat) (s : State) (code : Vm.Execution.Code) (t : State) : Prop :=
  ∃ gs, t.guards = s.guards ++ gs ∧
    ∀ w, n ≤ w → Opening.execute ctx w s.machine code = some ⟨t.machine,gs⟩

structure Exec (ctx : Context) (n : Nat) (s : State) (st : S) (t : State) : Prop where
  simple : Opening.localOnly [st] = true
  replay : Replay ctx n s (.stmt st) t
  access : ∀ ⦃amb xs h⦄, Holds amb s xs h →
    Access.Exec amb.key boundary amb.fs xs h st (Holds amb t) n

structure Seq (ctx : Context) (n : Nat) (s : State) (b : Body) (t : State) : Prop where
  simple : Opening.localOnly b = true
  replay : Replay ctx n s (.stmts b) t
  access : ∀ ⦃amb xs h⦄, Holds amb s xs h →
    Access.Runs amb.key boundary amb.fs xs h b (Holds amb t) n

theorem Replay.cost {code : Vm.Execution.Code} (hr : Replay ctx n s code t)
    (hn : n ≤ m) : Replay ctx m s code t := by
  obtain ⟨gs,hg,h⟩ := hr
  exact ⟨gs,hg,fun w hw => h w (hn.trans hw)⟩

theorem Exec.cost (hr : Exec ctx n s st t) (hn : n ≤ m) : Exec ctx m s st t :=
  ⟨hr.simple,hr.replay.cost hn,fun _ _ _ hs => (hr.access hs).cost hn⟩

theorem Seq.cost (hr : Seq ctx n s b t) (hn : n ≤ m) : Seq ctx m s b t :=
  ⟨hr.simple,hr.replay.cost hn,fun _ _ _ hs => (hr.access hs).cost hn⟩

theorem Seq.nil : Seq ctx 1 s [] s := by
  refine ⟨rfl,⟨[],(List.append_nil _).symm,?_⟩,fun _ _ _ hs => .nil hs⟩
  intro n hn; cases n with
  | zero => omega
  | succ => rfl

theorem emit_cons (ctx : Context) (σ : Opening.Machine) (st : S) (b : Body) (n : Nat) :
    Opening.execute ctx (n+1) σ (.stmts (st::b)) = (do
      let a ← Opening.execute ctx n σ (.stmt st)
      let c ← Opening.execute ctx n a.state (.stmts b)
      pure (a.thenDo c)) := rfl

theorem Exec.cons (ha : Exec ctx n s st t) (hb : Seq ctx n t b u) :
    Seq ctx (n+1) s (st::b) u := by
  refine ⟨?_,?_,fun _ _ _ hs => (ha.access hs).cons (fun _ _ hy => hb.access hy)⟩
  · simpa only [Opening.localOnly,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
      using And.intro ha.simple hb.simple
  · obtain ⟨as,has,ha'⟩ := ha.replay
    obtain ⟨bs,hbs,hb'⟩ := hb.replay
    refine ⟨as ++ bs,by rw [hbs,has,List.append_assoc],?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [emit_cons,ha' k (by omega)]
      simp only [Option.bind_some,Option.bind_eq_bind,hb' k (by omega)]
      rfl

theorem Exec.one (ha : Exec ctx n s st t) (hn : 1 ≤ n) :
    Seq ctx (n+1) s [st] t := ha.cons (Seq.nil.cost hn)

theorem emit_append (ctx : Context) {σ ρ τ : Opening.Machine} {gs hs : List Vm.Term}
    (ha : Opening.execute ctx n σ (.stmts a) = some ⟨ρ,gs⟩)
    (hb : Opening.execute ctx (n-a.length) ρ (.stmts b) = some ⟨τ,hs⟩) :
    Opening.execute ctx n σ (.stmts (a ++ b)) = some ⟨τ,gs ++ hs⟩ := by
  induction a generalizing σ n gs with
  | nil =>
    cases n with
    | zero => cases ha
    | succ n =>
      change some (Opening.plain σ) = _ at ha
      cases ha
      exact hb
  | cons st a ih =>
    cases n with
    | zero => cases ha
    | succ n =>
      rw [emit_cons] at ha
      obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨r',hr',h⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨ρ',gs'⟩ := r'
      cases h
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at hb
      rw [List.cons_append,emit_cons,hr]
      have ht := ih hr' hb
      simp only [Option.bind_eq_bind,Option.bind_some,ht,pure,Opening.Result.thenDo,
        List.append_assoc]

theorem Seq.append (ha : Seq ctx n s a t) (hb : Seq ctx m t b u)
    (ha' : n ≤ k) (hb' : a.length + m ≤ k) :
    Seq ctx k s (a ++ b) u := by
  refine ⟨?_,?_,fun _ _ _ hs =>
    (ha.access hs).append (fun _ _ hy => hb.access hy) ha' hb'⟩
  · simpa only [Opening.localOnly,List.all_append,Bool.and_eq_true] using And.intro ha.simple hb.simple
  · obtain ⟨as,has,ha''⟩ := ha.replay
    obtain ⟨bs,hbs,hb''⟩ := hb.replay
    exact ⟨as ++ bs,by rw [hbs,has,List.append_assoc],fun w hw =>
      emit_append ctx (ha'' w (by omega)) (hb'' _ (by omega))⟩

#assert_axioms Seq.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.cons [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
