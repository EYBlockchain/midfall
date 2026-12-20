import Midfall.Compiler.Permissions.Guards

/-! Memory annotations at the two-address verifier, including the caller of the
external evaluator. The analysis uses only the immutable VK to recover payload
words. The evaluator address, status, return data and available gas stay unknown. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open YulSemantics.EVM
open Source (Body)
open Permissions (Vars RealVars Binds spillGuard analyze boundary free high)

/-- All top-level assembly blocks with contract constants already substituted. -/
def checkAt (budget : Nat) (runtime : Bytes) (locals : Vars) (smoke front main : Body) : Bool :=
  YulSemantics.SyntaxEq.stmtsBeq (smoke.take 1) [spillGuard] &&
  YulSemantics.SyntaxEq.stmtsBeq (main.take 1) [spillGuard] &&
  analyze none boundary budget [] smoke &&
  analyze none (2^256) budget [] front &&
  analyze (some runtime.data.toList) boundary budget locals main

structure SafeAt (runtime : Bytes) (locals : Vars) (smoke front main : Body) : Prop where
  probe : ∀ {c : ExternalCalls} {g : ExternalGas}, c.Functional → g.Functional →
    ∀ s, Permissions.Safe c g (free s) [] s smoke
  first : ∀ {c g}, ∀ s, Permissions.Safe c g (free s) [] s front
  main : ∀ {c : ExternalCalls} {g : ExternalGas}, c.Functional → g.Functional →
    ∀ (s : EvmState) (vk : U256) (V : RealVars), Binds vk locals V →
    s.env.extCodeOf vk = runtime.data.toList → Permissions.Safe c g (free s) V s main

variable {budget : Nat} {runtime : Bytes} {locals : Vars} {smoke front main : Body}

private theorem guarded {b : Body} (h :
    YulSemantics.SyntaxEq.stmtsBeq (b.take 1) [spillGuard] = true) :
    ∃ rest, b = spillGuard :: rest := by
  have ht := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ h
  cases b with
  | nil => contradiction
  | cons x xs =>
    have e : x = spillGuard := (List.cons.inj ht).1
    exact ⟨xs,by rw [e]⟩

/-- A high free pointer triggers the concrete spill guard. No assumption on
the initial memory or the free pointer at any of the three blocks is needed. -/
theorem checkAt_sound (ok : checkAt budget runtime locals smoke front main = true) :
    SafeAt runtime locals smoke front main := by
  simp only [checkAt,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨probe,second⟩,a⟩,b⟩,d⟩ := ok
  constructor
  · intro c g hc hg s
    rcases le_or_gt (free s) boundary with low | hi
    · exact Permissions.empty a low s
    · obtain ⟨_,e⟩ := guarded probe
      rw [e]
      exact high hc hg hi
  · intro c g s
    exact Permissions.empty b (Nat.le_of_lt (BitVec.isLt (loadWord s.memory 64))) s
  · intro c g hc hg s vk V hv hk
    rcases le_or_gt (free s) boundary with low | hi
    · exact Permissions.analyze_sound d low hv
        ⟨fun _ e => hk.trans (Option.some.inj e),fun _ e => by contradiction⟩
    · obtain ⟨_,e⟩ := guarded second
      rw [e]
      exact high hc hg hi

/-- The same checker can certify an inline verifier. -/
theorem checkInline_sound {v : Source.Verifier}
    (ok : checkAt budget runtime [("vk",.key)] v.smoke (Solidity.front v)
      (Solidity.mainBlock v) = true) : Permissions.SafeBlocks runtime v :=
  let h := checkAt_sound ok
  ⟨h.probe,h.first,fun hc hg s vk hk =>
    h.main hc hg s vk [("vk",vk)] (.cons ⟨rfl,rfl⟩ .nil) hk⟩

def splitVars : Vars := [("quotientEvaluator",.unknown),("vk",.key)]

def checkBlocks (budget : Nat) (runtime : Bytes) (smoke front main : Body) : Bool :=
  checkAt budget runtime splitVars smoke front main

structure SafeBlocks (runtime : Bytes) (smoke front main : Body) : Prop where
  probe : ∀ {c : ExternalCalls} {g : ExternalGas}, c.Functional → g.Functional →
    ∀ s, Permissions.Safe c g (free s) [] s smoke
  first : ∀ {c g}, ∀ s, Permissions.Safe c g (free s) [] s front
  main : ∀ {c : ExternalCalls} {g : ExternalGas}, c.Functional → g.Functional →
    ∀ (s : EvmState) (vk qAddr : U256), s.env.extCodeOf vk = runtime.data.toList →
    Permissions.Safe c g (free s) [("quotientEvaluator",qAddr),("vk",vk)] s main

theorem checkBlocks_sound (ok : checkBlocks budget runtime smoke front main = true) :
    SafeBlocks runtime smoke front main :=
  let h := checkAt_sound ok
  ⟨h.probe,h.first,fun hc hg s vk qAddr hk =>
    h.main hc hg s vk [("quotientEvaluator",qAddr),("vk",vk)]
      (.cons ⟨rfl,True.intro⟩ (.cons ⟨rfl,rfl⟩ .nil)) hk⟩

#assert_axioms checkAt_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkInline_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkBlocks_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

