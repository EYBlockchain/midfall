import Midfall.Compiler.Coverage.Flow.AccessMoves

/-! Account for both a normal continuation and Solidity's early function leave in the permission engine. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open YulSemantics (hoist)
open Permissions Syntax.Access
open Direct (num word)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

namespace ClosingAccess

variable {key : Option (List UInt8)} {fs parent : Funs} {xs ys : Vars} {h k : Heap}
    {x : String} {a c e : E} {b whole : Body} {v u : Value} {p q i j n m d : Nat}
    {post : Vars → Heap → Prop} {l : Final.Layout} {z : Batch.Layout}
    {plan : Vm.Plan}

/-- The permission interpreter tracks early function returns separately from ordinary
execution and halts. Only the ordinary branch of the initial leave test can reach
the copy instructions. -/
def Allowed (key : Option (List UInt8)) (fs : Funs) (xs : Vars) (h : Heap)
    (b : Body) (d : Nat) : Prop :=
  ∀ n, d ≤ n → ((engine key boundary n).stmts fs xs h b).isSome = true

theorem next_ok {z : Result Vars} {f : Vars → Heap → Result Vars}
    (hz : z.isSome = true)
    (hf : ∀ s x m, z = some s → s.more = some (x,m) → (f x m).isSome = true) :
    (Permissions.next z f).isSome = true := by
  obtain ⟨s,rfl⟩ := Option.isSome_iff_exists.mp hz
  cases hm : s.more with
  | none => simp [Permissions.next,hm]
  | some p =>
    obtain ⟨x,m⟩ := p
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (hf _ _ _ rfl hm)
    simp [Permissions.next,hm,ht]

theorem leave_block (hn : 3 ≤ n) :
    (engine key boundary n).stmt fs xs h (.block [.leave]) = exitFun h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rfl

theorem leave_test (he : Free key boundary fs xs h e d) (hd : 3 ≤ d) (hn : d+1 ≤ n) :
    ∃ r, (engine key boundary n).stmt fs xs h (.cond e [.leave]) = some r ∧
      (r.more = none ∨ r.more = some (xs,h)) := by
  obtain ⟨v,hv⟩ := he
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    rcases hv n (by omega) with hz | ⟨_,_,hz,rfl,rfl⟩
    · rw [hz,next_stop]
      exact ⟨_,rfl,.inl rfl⟩
    · rw [hz,next_done]
      dsimp only [onTrue]
      rw [leave_block (by omega)]
      cases Permissions.test v with
      | none => exact ⟨_,rfl,.inr rfl⟩
      | some v => cases v <;> first | exact ⟨_,rfl,.inr rfl⟩ | exact ⟨_,rfl,.inl rfl⟩

theorem leave_then (he : Free key boundary fs xs h e d) (hd : 3 ≤ d)
    (hr : Runs key boundary fs xs h b post d) :
    Allowed key fs xs h (.cond e [.leave] :: b) (d+2) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨s,hs,hc⟩ := leave_test he hd (Nat.le_of_succ_le_succ hn)
    rw [stmts_cons,hs]
    apply next_ok rfl
    rintro _ x m heq hm
    cases heq
    rcases hc with hw|hw
    · rw [hw] at hm; contradiction
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans hm))
      exact (hr n (by omega)).ok

theorem before {s : S} (ha : Exec key boundary fs xs h s (Exact ys k) d)
    (hb : Allowed key fs ys k b d) : Allowed key fs xs h (s::b) (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [stmts_cons]
    rcases ha n (by omega) with hz|⟨_,_,hz,rfl,rfl⟩
    · rw [hz,next_stop]; rfl
    · rw [hz,next_done]; exact hb n (by omega)

#assert_axioms next_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms leave_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms leave_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms leave_then [propext, Classical.choice, Quot.sound] native []
#assert_axioms before [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
