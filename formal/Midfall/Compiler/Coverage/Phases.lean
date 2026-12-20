import Midfall.Compiler.Coverage.Queries
import Midfall.Generator.Protocol

/-! The phase remapper computes the identity permutation and safe offsets. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
variable {F : Type} {cs : ConstraintSystem F}

/-- Counting one-phase columns never fails, even for zero challenges. -/
theorem bumps (len start : Nat) (msg : String) :
    (List.replicate len 0).foldlM (fun ns p => bumpAt ns p msg) [start] =
      .ok [start + len] := by
  induction len generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldlM_cons]
    change (List.replicate n 0).foldlM _ [start + 1] = _
    rw [ih]
    congr 2
    omega

private def push (site₁ site₂ : String) (st : List Nat × List Nat) (p : Nat) :
    Except Fault (List Nat × List Nat) := do
  let (acc,state) := st
  let i ← getAt state p site₁
  let state ← bumpAt state p site₂
  .ok (acc ++ [i],state)

private theorem push_zero (site₁ site₂ : String) (acc : List Nat) (n : Nat) :
    push site₁ site₂ (acc,[n]) 0 = .ok (acc ++ [n],[n+1]) := rfl

private theorem scan (len start : Nat) (p q : String) :
    (List.replicate len 0).foldlM (push p q) (List.range start,[start]) =
      .ok (List.range (start+len),[start+len]) := by
  induction len generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldlM_cons,push_zero,←List.range_succ]
    change (List.replicate n 0).foldlM (push p q) (List.range (start+1),[start+1]) = _
    rw [ih,show start + 1 + n = start + (n + 1) by omega]

theorem remap (n : Nat) :
    ProtocolPlan.remapping 1 (List.replicate n 0) = .ok ([n],List.range n) := by
  unfold ProtocolPlan.remapping
  rw [show List.replicate 1 (0 : Nat) = [0] by rfl,bumps,Nat.zero_add]
  have hx := scan n 0 "proofs/solidity-verifier/src/lowering/protocol/mod.rs:392"
    "proofs/solidity-verifier/src/lowering/protocol/mod.rs:393"
  rw [Nat.zero_add] at hx
  change ((List.replicate n 0).foldlM
    (push "proofs/solidity-verifier/src/lowering/protocol/mod.rs:392"
      "proofs/solidity-verifier/src/lowering/protocol/mod.rs:393")
    (List.range 0,[0]) >>= fun res => Except.ok ([n],res.1)) = _
  rw [hx]
  rfl

theorem max_phase (n : Nat) :
    (List.replicate n 0).foldl (fun a b => max a b) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.foldl_cons]; exact ih

theorem Queries.phases (h : Queries cs) :
    max (cs.adviceColumnPhaseNats.toList.foldl (fun a b => max a b) 0)
      (cs.challengePhaseNats.toList.foldl (fun a b => max a b) 0) + 1 = 1 := by
  rw [h.single,h.noChallenges,max_phase]
  rfl


#assert_axioms bumps [propext, Classical.choice, Quot.sound] native []
#assert_axioms remap [propext, Classical.choice, Quot.sound] native []
#assert_axioms max_phase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Queries.phases [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
