import Midfall.Compiler.Coverage.Vm.NatWord

/-! Operand decoders for exactly the byte packing emitted by the arithmetic compiler. Both the high byte and the low masked offset of a token packet are recovered. -/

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

open Midfall.CheckedGenerator.Arithmetic (two four)
variable {i j u' : Nat}

theorem be_one (i : Nat) : be [i] = i := by simp [be]

theorem be_two (i : Nat) : be (two i) = i := by
  simp only [two,be,List.foldl_cons,List.foldl_nil]
  omega

theorem be_four (i : Nat) : be (four i) = i := by
  rw [four,be_append,be_two,be_two]
  rw [show (two (i%65536)).length = 2 from rfl,show (256:Nat)^2 = 65536 from rfl,Nat.mul_comm,
    Nat.div_add_mod]

theorem be_selector (i j : Nat) : be (i :: two j) = i * 65536 + j := by
  change be ([i] ++ two j) = _
  rw [be_append,be_one,be_two,show (two j).length = 2 from rfl,show (256:Nat)^2 = 65536 from rfl]

theorem be_token (i j : Nat) : be (i :: four j) = i * 4294967296 + j := by
  change be ([i] ++ four j) = _
  rw [be_append,be_one,be_four,show (four j).length = 4 from rfl,
    show (256:Nat)^4 = 4294967296 from rfl]

theorem Contents.opcode (h : Contents l g) (hr : Region l g)
    {ks : List Nat} (hf : Fetched g i (j :: ks)) :
    Vm.Execution.Arithmetic.byte.word 0 (chip l i) = word j := by
  have hh := h.high hr hf.first (by simp) (by simp)
  rw [be_one] at hh
  have hb := slice_digits _ _ _ j ((h.segment hf.first).symm ▸ List.mem_cons_self)
  change ((chip l i >>> 248) &&& word (2^8-1)) = _
  rw [mask (by decide),show chip l i >>> 248 = word j from hh,
    nat_word (by omega),Nat.mod_eq_of_lt (show j < 2^8 from hb)]

theorem Contents.index (h : Contents l g) (hr : Region l g) (hf : Fetched g i (two j)) :
    chip l i >>> 240 = word j := by
  have hh := h.high hr hf (by simp [two]) (by simp [two])
  rw [be_two] at hh
  exact hh

theorem Contents.selector (h : Contents l g) (hr : Region l g)
    (hf : Fetched g i (j :: two u')) :
    chip l i >>> 232 = word (j * 65536 + u') := by
  have hh := h.high hr hf (by simp [two]) (by simp [two])
  rw [be_selector] at hh
  exact hh

theorem bucket_index (hj : j < 256) (hg : u' < 65536) :
    word (j * 65536 + u') >>> 16 = word j := by
  rw [shift,nat_word (by omega)]
  congr 1
  omega

theorem bucket_gap (hj : j < 256) (hg : u' < 65536) :
    word (j * 65536 + u') &&& word 65535 = word u' := by
  rw [show (65535 : Nat) = 2^16-1 from rfl,mask (by decide),nat_word (by omega)]
  congr 1
  omega

theorem Contents.offset32 (h : Contents l g) (hr : Region l g)
    (hf : Fetched g i (j :: four u')) (hj : j < 256) (hu : u' < 4294967296) :
    (chip l i >>> 216) &&& word 4294967295 = word u' := by
  have hh := h.high hr hf (by simp [four,two]) (by simp [four,two])
  rw [be_token] at hh
  rw [show (4294967295 : Nat) = 2^32-1 from rfl,mask (by decide),
    show chip l i >>> 216 = word (j * 4294967296 + u') from hh,nat_word (by omega)]
  congr 1
  omega

#assert_axioms be_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms be_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms be_four [propext, Classical.choice, Quot.sound] native []
#assert_axioms be_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms be_token [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.opcode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms bucket_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms bucket_gap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Contents.offset32 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

