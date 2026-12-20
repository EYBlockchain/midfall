import Midfall.Compiler.Weights.BatchFront

/-! Prefix-product loop. Only the intermediate products after the first
input and before the final input are written into scratch. The six-word
modexp frame begins immediately after these prefixes. -/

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

def product (acc : FrR) (xs : List FrR) : FrR := xs.foldl (· * ·) acc

def prefixes (acc : FrR) : List FrR → List FrR
  | [] => []
  | v::vs => (acc*v) :: prefixes (acc*v) vs

@[simp] theorem prefix_length (gp : FrR) (xs : List FrR) :
    (prefixes gp xs).length = xs.length := by
  induction xs generalizing gp <;> simp [prefixes, *]

theorem product_cons (gp x : FrR) (xs : List FrR) :
    product gp (x::xs) = product (gp*x) xs := rfl

theorem product_snoc (gp : FrR) (xs : List FrR) (x : FrR) :
    product gp (xs ++ [x]) = product gp xs * x := by simp [product]

theorem prefix_snoc (gp : FrR) (xs : List FrR) (x : FrR) :
    prefixes gp (xs ++ [x]) = prefixes gp xs ++ [product gp xs * x] := by
  induction xs generalizing gp with
  | nil => rfl
  | cons y ys ih => simp [prefixes, product_cons, ih]

theorem product_nonzero {xs : List FrR} (h : gp ≠ 0) (hx : ∀ x ∈ xs, x ≠ 0) :
    product gp xs ≠ 0 := by
  induction xs generalizing gp with
  | nil => exact h
  | cons x xs ih =>
    rw [product_cons]
    exact ih (mul_ne_zero h (hx _ List.mem_cons_self))
      (fun y h => hx _ (List.mem_cons_of_mem _ h))

theorem empty_post {V : VEnv (Dialect c gas)} : One f V s (.block []) V s :=
  Sequence.scope Step.seqNil (restore_keep rfl)

theorem forward_loop (f : FunEnv (Dialect c gas)) {xs : List FrR}
    (hp : p+32*xs.length+32=e) (hb : e < 2^256) (ha : a ≤ p)
    (hq : q+32*xs.length ≤ a) (hs : stored s p xs) (gp : FrR) (b : Nat) :
    ∃ u, Loop f (going a e b p q gp) s forwardTest [] forwardBody
        (going a e b (p+32*xs.length) (q+32*xs.length) (product gp xs)) u ∧
      Writes s u q (q+32*xs.length) ∧ stored u q (prefixes gp xs) := by
  induction xs generalizing p q s gp with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hp ⊢
    refine ⟨s, ?_, Writes.refl .., stored_nil _ _⟩
    exact Step.loopDone (lt_false (p := p) (q := e-32) (Step.var rfl)
      (sub (p := e) (Step.var rfl) (number_eval _ _ _ 32) (by omega) hb)
      (by omega) (by omega)) rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hp hq ⊢
    obtain ⟨hx,ht⟩ := stored_cons.mp hs
    let u := store (touchMemory s p 32) q (frWord (gp*x))
    have hu : Writes s u q (q+32) :=
      (Writes.touch s q (q+32) p).trans (Writes.put ..)
    obtain ⟨t,hloop,hw,hvals⟩ := ih (p := p+32) (q := q+32) (s := u)
      (by omega) (by omega) (by omega) (hu.preserve (.inr (by omega)) ht) (gp*x)
    rw [show p+32*(xs.length+1) = p+32+32*xs.length by omega,
      show q+32*(xs.length+1) = q+32+32*xs.length by omega, product_cons]
    refine ⟨t, ?_, hu.merge hw (by omega) (by omega), stored_cons.mpr ⟨?_, hvals⟩⟩
    · refine iter (lt_true (p := p) (q := e-32) (Step.var rfl)
        (sub (p := e) (Step.var rfl) (number_eval _ _ _ 32) (by omega) hb)
        (by omega) (by omega)) (push (by omega) (by omega) hx) ?_ hloop
      exact empty_post
    · exact (hw.word (.inl le_rfl)).trans (Writes.cell _)

theorem forward_exec (f : FunEnv (Dialect c gas)) {xs : List FrR}
    (hp : p+32*xs.length+32=e) (hb : e < 2^256) (ha : a ≤ p)
    (hq : q+32*xs.length ≤ a) (hs : stored s p xs) (gp : FrR) (b : Nat) :
    ∃ u, One f (going a e b p q gp) s forward
        (going a e b (p+32*xs.length) (q+32*xs.length) (product gp xs)) u ∧
      Writes s u q (q+32*xs.length) ∧ stored u q (prefixes gp xs) := by
  obtain ⟨u,he,hw,hs⟩ := forward_loop ([]::f) hp hb ha hq hs gp b
  exact ⟨u, scoped_for Step.seqNil he rfl, hw, hs⟩

#assert_axioms forward_exec [propext, Classical.choice, Quot.sound] native []

end Batch

end Midfall.CheckedGenerator.Weights

