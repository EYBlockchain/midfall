import Midfall.Compiler.Coverage.Metadata

/-! The scheduled read walk consumes exactly each homogeneous commitment section. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.Generator.ProofCalldataLayout

namespace WirePlan

variable {p : ProtocolPlan} {i n : Nat} {c : CommitmentRead}
  {xs ys : List CommitmentRead}

def bump (p : ProtocolPlan) (c : CommitmentRead) (i _ : Nat) : Except Fault Nat := do
  if p.proof.commitments[i]? != some c then
    throw (Fault.panic "proofs/solidity-verifier/src/lowering/abi/proof.rs:106")
  Except.ok (i + 1)

theorem advance (h : p.proof.commitments.drop i = xs ++ ys) :
    p.proof.commitments.drop (i + xs.length) = ys := by
  rw [← List.drop_drop,h,List.drop_left]

theorem advance_repeat (h : p.proof.commitments.drop i = List.replicate n c ++ ys) :
    p.proof.commitments.drop (i + n) = ys := by
  simpa only [List.length_replicate] using advance h

theorem bump_ok (h : p.proof.commitments.drop i = c :: xs) (j : Nat) :
    bump p c i j = .ok (i+1) := by
  have h0 := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at h0
  have he : (some c != some c) = false := by cases c <;> rfl
  simp only [bump,h0,he,Bool.false_eq_true,ite_false]

theorem read (ls : List Nat)
    (h : p.proof.commitments.drop i = List.replicate ls.length c ++ xs) :
    ls.foldlM (bump p c) i = .ok (i+ls.length) := by
  induction ls generalizing i with
  | nil => rfl
  | cons j js ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append] at h
    have h1 : p.proof.commitments.drop (i+1) = List.replicate js.length c ++ xs := by
      rw [← List.drop_drop,h]; rfl
    rw [List.foldlM_cons,bump_ok h]
    change js.foldlM (bump p c) (i+1) = _
    rw [ih h1,List.length_cons,show i + 1 + js.length = i + (js.length + 1) by omega]

theorem take_ok (h : p.proof.commitments.drop i = List.replicate n c ++ xs)
    (cursor : Nat) (label : String) :
    takeCommitmentSection p i cursor c n label =
      .ok (ProofSection.new cursor n g1Bytes,i+n,cursor+n*g1Bytes) := by
  have hr := read (p := p) (c := c) (i := i) (xs := xs) (List.range n)
    (by simpa only [List.length_range])
  rw [List.length_range] at hr
  unfold takeCommitmentSection
  unfold bump at hr
  rw [hr]
  rfl

end WirePlan


#assert_axioms WirePlan.advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.advance_repeat [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.bump_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.take_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
