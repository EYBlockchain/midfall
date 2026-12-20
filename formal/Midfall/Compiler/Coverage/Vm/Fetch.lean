import Midfall.Compiler.Coverage.Vm.ByteRead

/-! A partition of a packet into an opcode, operand bytes and remaining program. All reads are slices of the VK's observed runtime image. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Generator (bytesToNats)
variable {ds bs : List Nat} {i j : Nat}

def Contents (l : Vm.Plan) (g : PlannedQuotient) : Prop :=
  Vm.PayloadAt l.vk g (l.vk.quotientConstOffsetWords.getD 0)
    (l.vk.quotientProgramOffsetWords.getD 0)

structure Fetched (g : PlannedQuotient) (i : Nat) (ds : List Nat) : Prop where
  fits : i + ds.length ≤ g.program.len
  used : ∃ tail, (bytesToNats g.build.bytes).drop i = ds ++ tail

theorem Fetched.full (h : Contents l g) (he : bytesToNats g.build.bytes = ds) :
    Fetched g 0 ds := by
  subst ds
  exact ⟨by rw [Midfall.Lowering.bytesToNats_length,Nat.zero_add,h.2.2.2.2.2.1],
    [],by simp⟩

theorem Fetched.left (h : Fetched g i (ds ++ bs)) : Fetched g i ds := by
  obtain ⟨hf,tail,ht⟩ := h
  rw [List.length_append] at hf
  exact ⟨by omega,bs ++ tail,ht.trans (List.append_assoc ..)⟩

theorem Fetched.right (h : Fetched g i (ds ++ bs)) : Fetched g (i+ds.length) bs := by
  obtain ⟨hf,tail,ht⟩ := h
  rw [List.length_append,← Nat.add_assoc] at hf
  exact ⟨hf,tail,by rw [← List.drop_drop,ht,List.append_assoc,List.drop_left]⟩

theorem Fetched.first {j : Nat} (h : Fetched g i (j :: ds)) : Fetched g i [j] :=
  Fetched.left (bs := ds) h

theorem Fetched.rest {j : Nat} (h : Fetched g i (j :: ds)) : Fetched g (i+1) ds :=
  Fetched.right (ds := [j]) h

theorem Contents.segment (h : Contents l g) (hf : Fetched g i ds) :
    Vm.slice l.vk.runtimeBytes (1 + (offset l+i)) ds.length = ds := by
  obtain ⟨hn,tail,ht⟩ := hf
  rw [h.2.2.2.2.2.1] at hn
  rw [offset,← Nat.add_assoc,Vm.PayloadAt.segment h hn,ht,List.take_left]

theorem Contents.decode (h : Contents l g) (hr : Region l g) (hf : Fetched g i ds)
    (hp : 0 < ds.length) (hn : ds.length ≤ 32) :
    (chip l i).toNat / (256^(32-ds.length)) = be ds :=
  upper _ (hr.guard (by have := hf.fits; omega)) hn (h.segment hf)

theorem Contents.constant (h : Contents l g) {w : Word256} (hj : g.build.consts[j]? = some w) :
    window l.vk (coeff l j) = w := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hj
  have hc := Vm.slice_part h.2.2.2.2.2.2.2.1
    (start := 32*j) (n := 32) (by omega)
  rw [window_runtime,coeff,Nat.mul_add,← Nat.add_assoc]
  apply Solidity.slice_read
  rw [hc]
  have he : g.build.consts = g.build.consts.take j ++
      (g.build.consts[j] :: g.build.consts.drop (j+1)) :=
    (List.take_append_drop j g.build.consts).symm.trans (by
      rw [List.drop_eq_getElem_cons hi])
  have hn : (Vm.tableBytes (g.build.consts.take j)).length = 32*j := by
    rw [Vk.table_length,List.length_take,Nat.min_eq_left hi.le]
  conv_lhs => arg 2; arg 2; arg 1; rw [he]
  simp only [Vm.tableBytes,List.flatMap_append,List.flatMap_cons] at hn ⊢
  rw [List.drop_left' hn,List.take_left' (by simp [bytesToNats,Midfall.LoweringV2.wordToBytesBE_size])]

#assert_axioms Fetched.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fetched.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fetched.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fetched.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fetched.rest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.constant [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

