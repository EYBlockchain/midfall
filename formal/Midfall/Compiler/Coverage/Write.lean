import Midfall.Compiler.Coverage.Metadata

/-! Single-word writes to the actual evaluation allocation tables. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

abbrev Cell := Generator.Word
abbrev Reading := EvalRead × Cell

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

/-- The local update of `Data.new`, named to support induction on a prefix.
The linking theorem reduces the original fold using definitional equality.
Failure sites are kept so this also agrees off the successful path. -/
def write (st : DataEvalSlots) (pair : Reading) : Except Fault DataEvalSlots :=
  let (read, word) := pair
  match read with
  | .committedInstance q =>
    Except.ok ({ st with committedInstanceEvals := hashMapInsert q.tuple word st.committedInstanceEvals } : DataEvalSlots)
  | .advice q =>
    Except.ok ({ st with adviceEvals := hashMapInsert q.tuple word st.adviceEvals } : DataEvalSlots)
  | .fixed q =>
    Except.ok ({ st with fixedEvals := hashMapInsert q.tuple word st.fixedEvals } : DataEvalSlots)
  | .permutationCommon column =>
    Except.ok ({ st with permutationEvals := hashMapInsert column word st.permutationEvals } : DataEvalSlots)
  | .permutationZ set kind => do
    let cur ← listGetMut st.permutationZSlots set
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:453"
    let slot := match kind with
      | .cur => (some word, cur.2.1, cur.2.2)
      | .next => (cur.1, some word, cur.2.2)
      | .last => (cur.1, cur.2.1, some word)
    let slots ← listSetMut st.permutationZSlots set slot
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:453"
    Except.ok ({ st with permutationZSlots := slots } : DataEvalSlots)
  | .lookupMultiplicity lookup => do
    let row ← listGetMut st.lookupSlots lookup
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:461"
    let row2 := (some word, row.2.1, row.2.2.1, row.2.2.2)
    let slots ← listSetMut st.lookupSlots lookup row2
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:461"
    Except.ok ({ st with lookupSlots := slots } : DataEvalSlots)
  | .lookupHelper lookup chunk => do
    let row ← listGetMut st.lookupSlots lookup
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:468"
    let helpers := row.2.1
    let _slot ← listGetMut helpers chunk
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:468"
    let helpers2 ← listSetMut helpers chunk (some word)
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:468"
    let row2 := (row.1, helpers2, row.2.2.1, row.2.2.2)
    let slots ← listSetMut st.lookupSlots lookup row2
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:468"
    Except.ok ({ st with lookupSlots := slots } : DataEvalSlots)
  | .lookupAccumulator lookup rotation => do
    let row ← listGetMut st.lookupSlots lookup
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:472"
    let row2 ←
      if rotation == 0 then Except.ok (row.1, row.2.1, some word, row.2.2.2)
      else if rotation == 1 then Except.ok (row.1, row.2.1, row.2.2.1, some word)
      else throw (Fault.panic "proofs/solidity-verifier/src/lowering/encoding/mod.rs:476")
    let slots ← listSetMut st.lookupSlots lookup row2
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:472"
    Except.ok ({ st with lookupSlots := slots } : DataEvalSlots)
  | .trash index => do
    let _cur ← listGetMut st.trashcanSlots index
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:480"
    let slots ← listSetMut st.trashcanSlots index (some word)
      "proofs/solidity-verifier/src/lowering/encoding/mod.rs:480"
    Except.ok ({ st with trashcanSlots := slots } : DataEvalSlots)

def pairs (f : Nat → Cell) (start : Nat) (xs : List EvalRead) : List Reading :=
  xs.zip ((List.range' start xs.length).map f)

def walk (f : Nat → Cell) (start : Nat) (st : DataEvalSlots) (xs : List EvalRead) :=
  (pairs f start xs).foldlM write st

theorem pairs_append :
    pairs f start (xs ++ ys) = pairs f start xs ++ pairs f (start + xs.length) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,pairs,List.length_cons,List.range'_succ,List.map_cons,
      List.zip_cons_cons,List.cons.injEq,true_and]
    unfold pairs at ih
    rw [ih,show start+1+xs.length = start+(xs.length+1) by omega]

theorem walk_nil : walk f start st [] = .ok st := rfl

theorem walk_cons (x : EvalRead) :
    walk f start st (x::xs) = (write st (x,f start) >>= fun next => walk f (start+1) next xs) := by
  rw [walk,pairs,List.length_cons,List.range'_succ,List.map_cons,List.zip_cons_cons,
    List.foldlM_cons]; rfl

theorem walk_append (h : walk f start st xs = .ok out) (ys : List EvalRead) :
    walk f start st (xs ++ ys) = walk f (start + xs.length) out ys := by
  unfold walk at *
  rw [pairs_append,List.foldlM_append,h]
  rfl

theorem get_here {α : Type} (l r : List α) (x : α) (site : String) :
    listGetMut (l ++ x :: r) l.length site = .ok x := by rw [listGetMut,List.drop_left]; rfl

theorem set_here {α : Type} (l r : List α) (x y : α) (site : String) :
    listSetMut (l ++ x :: r) l.length y site = .ok (l ++ y :: r) := by
  have lt : l.length < (l ++ x :: r).length := by simp
  rw [listSetMut,ite_eq_left lt,List.take_left,← List.drop_drop,List.drop_left,
    List.append_assoc]
  rfl

end Allocation


#assert_axioms Allocation.pairs_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.walk_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.walk_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.walk_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.get_here [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.set_here [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
