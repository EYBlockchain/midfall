import Midfall.Compiler.Weights.BatchInverse

/-! Descending recovery of every inverse in place. The induction removes
one prefix and one denominator from the right. In particular the
already recovered final words survive all subsequent stores. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

namespace Batch

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {s : EvmState} {a b p q e : Nat} {x y z gp last total : FrR}

def cursor (a e b : Nat) (last total first : FrR) (xs : List FrR) (x : FrR) : Vars :=
  back a e b (a+32+32*xs.length) (b+32*xs.length-32) last total (product first xs*x)⁻¹

def tailVars (a e b : Nat) (last total first second : FrR) : Vars :=
  back a e b (a+32) (b-32) last total (first*second)⁻¹

def results (a e b : Nat) (last total first second : FrR) : Vars :=
  ("inv_second",frWord second⁻¹)::("inv_first",frWord first⁻¹)::
    tailVars a e b last total first second

theorem finish_rows (s : EvmState) (a : Nat) (x y : FrR) :
    Writes s (finishState s a x y) a (a+32+32) ∧
    stored (finishState s a x y) a [x⁻¹,y⁻¹] := by
  let u := touchMemory (touchMemory s (a+32) 32) a 32
  have h1 : Writes s u a (a+32) :=
    (Writes.touch _ _ _ _).trans (Writes.touch _ _ _ _)
  have h2 := Writes.put u a (frWord x⁻¹)
  have h3 := Writes.put (store u a (frWord x⁻¹)) (a+32) (frWord y⁻¹)
  refine ⟨(h1.trans h2).merge h3 (by omega) (by omega), stored_cons.mpr ⟨?_,stored_cons.mpr ⟨?_,stored_nil _ _⟩⟩⟩
  · exact (h3.word (.inl le_rfl)).trans (Writes.cell _)
  · exact Writes.cell _

set_option maxHeartbeats 650000 in
theorem recover (f : FunEnv (Dialect c gas)) {first : FrR} {xs : List FrR}
    (hb : 32 ≤ b) (ha : b+32*xs.length ≤ a) (hfit : a+32+32*xs.length+32 < 2^256)
    (h0 : heap s a = frWord first) (h : stored s (a+32) (xs ++ [x]))
    (hg : stored s b (prefixes first xs))
    (hn : first ≠ 0) (hx : ∀ z ∈ xs, z ≠ 0) (hne : x ≠ 0)
    (e : Nat) (last total : FrR) :
    ∃ second t u,
      Loop ([]::f) (cursor a e b last total first xs x) s backwardTest [] backwardBody
        (tailVars a e b last total first second) t ∧
      Run f (tailVars a e b last total first second) t endBody
        (results a e b last total first second) u ∧
      Writes s u a (a+32+32*xs.length+32) ∧
      stored u a ((first::(xs++[x])).map (·⁻¹)) := by
  induction xs using List.reverseRecOn generalizing s x with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hfit ⊢
    have hx0 := (stored_cons.mp h).1
    obtain ⟨hw,hs⟩ := finish_rows s a first x
    refine ⟨x,s,_,?_,finish_exec (by omega) h0 hx0 hn hne,hw,hs⟩
    exact Step.loopDone (lt_false (p := a+32) (q := a+32) (Step.var rfl) (Step.var rfl)
      le_rfl (by omega)) rfl
  | append_singleton xs y ih =>
    simp only [List.length_append, List.length_singleton] at ha hfit ⊢
    obtain ⟨hr,he⟩ := stored_snoc.mp h
    rw [List.length_append, List.length_singleton] at he
    rw [prefix_snoc] at hg
    obtain ⟨hpre,hprod⟩ := stored_snoc.mp hg
    rw [prefix_length] at hprod
    have hy : y ≠ 0 := hx y (by simp)
    have hrest : ∀ z ∈ xs, z ≠ 0 := fun z hz => hx _ (List.mem_append_left _ hz)
    have hgp := mul_ne_zero (product_nonzero hn hrest) hy
    let m := a + 32 + 32*(xs.length+1)
    let q := b + 32*xs.length
    let v := popState s m q x
    have hv : Writes s v m (m+32) := pop_writes .. 
    have hl : q + 32 ≤ a := by dsimp [q]; omega
    have hm : m = a+32+32*xs.length+32 := by dsimp [m]; omega
    have h0' : heap v a = frWord first := (hv.word (by omega)).trans h0
    have hr' : stored v (a+32) (xs++[y]) :=
      hv.preserve (by rw [List.length_append, List.length_singleton]; omega) hr
    have hp' : stored v b (prefixes first xs) := hv.preserve (by rw [prefix_length]; omega) hpre
    obtain ⟨second,t,u,hloop,hend,hw,hs⟩ :=
      ih (x := y) (s := v) (by omega) (by omega) h0' hr' hp' hrest hy
    rw [← hm] at hw
    refine ⟨second,t,u,?_,hend,?_,?_⟩
    · unfold cursor
      rw [List.length_append, List.length_singleton, product_snoc,
        show b+32*(xs.length+1)-32 = q by dsimp [q]; omega]
      have step : One ([]::f) (back a e b m q last total (product first xs * y * x)⁻¹) s
          (.block backwardBody) (cursor a e b last total first xs y) v := by
        have hpop := pop (f := []::f) (a := a) (e := e) (b := b) (last := last) (total := total)
          (p := m) (q := q) (by omega) (by omega) (by omega) (by omega) he hprod hgp hne
        rw [show m-32 = a+32+32*xs.length by omega] at hpop
        exact hpop
      exact iter (lt_true (p := a+32) (q := m) (Step.var rfl) (Step.var rfl)
        (by omega) (by omega)) step empty_post hloop
    · exact (hv.widen (by omega) le_rfl).trans (hw.widen le_rfl (by omega))
    · rw [← List.cons_append, List.map_append, List.map_singleton, stored_snoc, List.length_map,
        List.length_cons, List.length_append, List.length_singleton]
      refine ⟨hs,?_⟩
      rw [show a+32*(xs.length+1+1) = m by omega]
      exact (hw.word (.inr le_rfl)).trans (Writes.cell _)

theorem backward_exec (f : FunEnv (Dialect c gas)) {first : FrR} {xs : List FrR}
    (hb : 32 ≤ b) (ha : b+32*xs.length ≤ a) (hfit : a+32+32*xs.length+32 < 2^256)
    (h0 : heap s a = frWord first) (h : stored s (a+32) (xs ++ [x]))
    (hg : stored s b (prefixes first xs))
    (hn : first ≠ 0) (hx : ∀ z ∈ xs, z ≠ 0) (hne : x ≠ 0)
    (e : Nat) (last total : FrR) :
    ∃ second u,
      Run f (cursor a e b last total first xs x) s ([backward] ++ endBody)
        (results a e b last total first second) u ∧
      Writes s u a (a+32+32*xs.length+32) ∧
      stored u a ((first::(xs++[x])).map (·⁻¹)) := by
  obtain ⟨second,t,u,hloop,hend,hw,hs⟩ := recover f hb ha hfit h0 h hg hn hx hne e last total
  exact ⟨second,u,Step.seqCons (scoped_for Step.seqNil hloop rfl) hend,hw,hs⟩

#assert_axioms backward_exec [propext, Classical.choice, Quot.sound] native []

end Batch

end Midfall.CheckedGenerator.Weights

