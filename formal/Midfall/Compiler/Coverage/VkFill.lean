import Midfall.Compiler.Coverage.VkExt

/-! Successful constant and packed program writes, with all unused tail cells preserved. The invariant identifies every word of the resulting payload. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkFillG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkFillG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


def put (label site : String) (off : Nat) (v : Halo2VerifyingKey) (x : Word256 × Nat) :
    Except Fault Halo2VerifyingKey := do
  let cs ← listSetMut v.constants (off + x.2) (label,x.1) site
  pure { v with constants := cs }

def padded (l : String) (count : Nat) (ws : List Word256) : Constants :=
  ws.map (Prod.mk l) ++ List.replicate (count-ws.length) (l,0)

theorem padded_length {n : Nat} {ws : List Word256} (l : String) (h : ws.length ≤ n) :
    (padded l n ws).length = n := by
  simp [padded,Nat.add_sub_of_le h]

theorem packed_length (b : Bytes) :
    (PackedProgramCodec.encodeWords b).length = PackedProgramCodec.wordLenForBytes b.size := by
  rw [encodeWords_length]
  simp [Generator.bytesToList]

private theorem overwrite (a b : Constants) (x y : String × Word256) (site : String) :
    listSetMut (a ++ (x :: b)) a.length y site = .ok (a ++ (y :: b)) := by
  have lt : a.length < (a ++ (x :: b)).length := by simp
  have hd : (a ++ (x :: b)).drop (a.length+1) = b := by
    rw [← List.drop_drop,List.drop_left]
    rfl
  rw [listSetMut,ite_eq_left lt,List.take_left,hd,List.append_assoc]
  rfl

theorem fill (l site : String) (off : Nat) (v : Halo2VerifyingKey) (a b : Constants)
    (ws : List Word256) (j n : Nat) (ha : a.length = off+j) (hn : ws.length ≤ n) :
    (ws.zipIdx j).foldlM (put l site off)
      {v with constants := a ++ List.replicate n (l,0) ++ b} =
        .ok {v with constants := a ++ padded l n ws ++ b} := by
  induction ws generalizing a j n with
  | nil => simp [padded,pure,Except.pure]
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hp : (a ++ [(l,x)]).length = off+(j+1) := by simp [ha,Nat.add_assoc]
      have hxs : xs.length ≤ n := by simpa using hn
      have he : put l site off {v with constants := a ++ List.replicate (n+1) (l,0) ++ b}
          (x,j) = .ok {v with constants := (a ++ [(l,x)]) ++ List.replicate n (l,0) ++ b} := by
        simp only [put,List.replicate_succ,List.append_assoc,List.cons_append,List.nil_append,
          ← ha,overwrite,bind,Except.bind]
        rfl
      rw [List.zipIdx_cons,List.foldlM_cons,he]
      simp only [bind,Except.bind]
      rw [ih _ _ _ hp hxs]
      simp [padded,List.append_assoc]

theorem fill_consts (off : Nat) (v : Halo2VerifyingKey) (a b : Constants) (ws : List Word256)
    (n : Nat) (ha : a.length = off) (hn : ws.length ≤ n) :
    ws.zipIdx.foldlM (fillConstStep off)
      {v with constants := a ++ List.replicate n ("quotient_const",0) ++ b} =
        .ok {v with constants := a ++ padded "quotient_const" n ws ++ b} :=
  fill _ "proofs/solidity-verifier/src/lowering/vk.rs:444" off v a b ws 0 n ha hn

theorem fill_program (off : Nat) (v : Halo2VerifyingKey) (a : Constants) (ws : List Word256)
    (n : Nat) (ha : a.length = off) (hn : ws.length ≤ n) :
    ws.zipIdx.foldlM (fillProgramStep off)
      {v with constants := a ++ List.replicate n ("quotient_program",0)} =
        .ok {v with constants := a ++ padded "quotient_program" n ws} := by
  have h := fill "quotient_program" "proofs/solidity-verifier/src/lowering/vk.rs:447" off v
    a [] ws 0 n ha hn
  simp only [List.append_nil] at h
  exact h


end Vk

#assert_axioms Vk.padded_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.packed_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fill [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fill_consts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fill_program [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

