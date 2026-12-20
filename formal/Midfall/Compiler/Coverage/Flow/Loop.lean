import Midfall.Compiler.Coverage.Flow.Segment

/-! One fuel bound for all three byte-stride loops over the proof. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

abbrev window := Nat → Nat → Nat → Vars
abbrev pre (F : window) (p n d stop : Nat) : Vars := ("end",lit stop)::F p n d
def testEnd := yop .lt [yvar "proof_cptr",yvar "end"]
def beginAt (bytes : Nat) : Block := [ylet "end" (yop .add [yvar "proof_cptr",ylit bytes])]
def repeatAt (bytes : Nat) (body : Block) := yfor (beginAt bytes) testEnd [] body

structure Band (tm stride : Nat) (body : Block) (F : window)
    (make : Nat → Slot) (rows : Nat → Nat → List Slot) : Prop where
  pos : 0 < stride
  zero : ∀ d, rows d 0 = []
  next : ∀ d k, rows d (k+1) = make d :: rows (d+stride) k
  adv : ∀ d p, (make d).advance p = p+stride
  grow : ∀ d n, (make d).nextSize n = n+stride
  cursor : ∀ p n d, find "proof_cptr" (F p n d) (lit p)
  len : ∀ p n d, (F p n d).length = (F 0 0 0).length
  step : ∀ p n d stop, p+stride < cap → tm+n < cap → d < cap →
    Does tm 16 (pre F p n d stop) (yblock body)
      (pre F (p+stride) (n+stride) (d+stride) stop) ((make d).effects tm p n)

variable {tm s p n d k stop : Nat} {body : Block} {F : window}
  {make : Nat → Slot} {rows : Nat → Nat → List Slot}

theorem stride_succ (s k : Nat) : s*(k+1) = s+s*k :=
  (Nat.mul_succ s k).trans (Nat.add_comm ..)

theorem Band.ends (h : Band tm s body F make rows) (p n d k : Nat) :
    Ends p n (p+s*k) (n+s*k) (rows d k) := by
  induction k generalizing p n d with
  | zero => rw [h.zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero]; exact Ends.nil p n
  | succ k ih =>
    rw [h.next,stride_succ,← Nat.add_assoc,← Nat.add_assoc]
    have h1 := Ends.one (make d) p n
    rw [h.adv,h.grow] at h1
    exact h1.join (ih (p+s) (n+s) (d+s))

theorem empty_block (tm : Nat) (σ : Vars) : Does tm 2 σ (yblock []) σ [] :=
  scope (empty tm σ) rfl (pop_eq rfl)

theorem Band.loop (h : Band tm s body F make rows)
    (hp : p+s*k < cap) (ht : tm+n+s*k < cap) (hd : d+s*k < cap)
    (he : p+s*k = stop) :
    Runs tm (k+16) (pre F p n d stop) (.loop testEnd [] body)
      (pre F (p+s*k) (n+s*k) (d+s*k) stop) (script tm p n (rows d k)) := by
  induction k generalizing p n d with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hp he ⊢
    subst stop
    rw [h.zero,script]
    apply loop_exit (k := 15)
    intro f hf
    exact bound_false ((h.cursor p n d).push (by decide)) (find.front ..) hp (by omega)
  | succ k ih =>
    rw [stride_succ,← Nat.add_assoc] at hp ht hd he
    have ht' : tm+(n+s)+s*k < cap := by omega
    have h1 := ih hp ht' hd he
    rw [stride_succ,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,
      h.next,script,h.adv,h.grow]
    have hlt : p < stop := by have := h.pos; omega
    have htst : ∀ f, k+16 ≤ f → test (pre F p n d stop) f testEnd = some 1 :=
      fun f hf => bound_true ((h.cursor p n d).push (by decide)) (find.front ..)
        hlt (by omega) (by omega)
    exact (loop_next htst (by decide)
      ((h.step p n d stop (by omega) (by omega) (by omega)).more (by omega))
      ((empty_block tm _).more (by omega)) h1).more (by omega)

theorem Band.walk (h : Band tm s body F make rows)
    (hp : p+s*k < cap) (ht : tm+n+s*k < cap) (hd : d+s*k < cap) :
    Segment tm (k+18) p n (p+s*k) (n+s*k) (F p n d) [repeatAt (s*k) body]
      (F (p+s*k) (n+s*k) (d+s*k)) (rows d k) := by
  refine ⟨single ?_,h.ends p n d k⟩
  have hi := single (let_add tm (h.cursor p n d) "end" (s*k))
  have hl := h.loop hp ht hd rfl
  exact loop_start (init := beginAt (s*k)) rfl (hi.more (by omega)) hl
    (pop_cons ((h.len _ _ _).trans (h.len p n d).symm))

#assert_axioms Band.walk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
