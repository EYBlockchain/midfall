import Midfall.Compiler.Coverage.Write

/-! Hash-map insertion order for distinct query keys. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

theorem column_eq (a b : Column) : (a == b) = true ↔ a = b := by
  rcases a with ⟨i,s⟩; rcases b with ⟨j,t⟩
  cases s <;> cases t <;> simp [BEq.beq,instBEqColumn.beq,instBEqAny.beq]
  rename_i a b
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
  simp [instBEqAdvice.beq]
  intro _
  exact (show (a == b) = true ↔ _ from beq_iff_eq)

theorem columns_lawful : LawfulBEq Column where
  rfl := (column_eq _ _).mpr rfl
  eq_of_beq := (column_eq _ _).mp

variable {α β : Type}

def assign (f : Nat → Cell) : Nat → List α → List (α × Cell)
  | _,[] => []
  | a,x::xs => (x,f a)::assign f (a+1) xs

theorem domain (ks : List α) : (assign f start ks).map Prod.fst = ks := by
  induction ks generalizing start with
  | nil => rfl
  | cons x xs ih => rw [assign,List.map_cons,ih]

theorem fresh [BEq α] [LawfulBEq α] {head : α} {acc : List (α × Cell)} {ks : List α}
    (hd : (acc.map Prod.fst ++ head :: ks).Nodup) (v : Cell) :
    hashMapInsert head v acc = acc ++ [(head,v)] := by
  have hc : (acc.any fun e => e.1 == head) = false := by
    rw [List.any_eq_false]
    intro x hx eq
    exact (List.nodup_append.mp hd).2.2 _ (List.mem_map_of_mem hx) _
      List.mem_cons_self (eq_of_beq eq)
  rw [hashMapInsert,hc]
  rfl

theorem writes [BEq α] [LawfulBEq α]
    (reader : β → EvalRead) (key : β → α)
    (table : List (α × Cell) → DataEvalSlots)
    (put : ∀ acc b v, write (table acc) (reader b,v) =
      .ok (table (hashMapInsert (key b) v acc))) (bs : List β)
    {acc : List (α × Cell)} (hd : (acc.map Prod.fst ++ bs.map key).Nodup) :
    walk f start (table acc) (bs.map reader) =
      .ok (table (acc ++ assign f start (bs.map key))) := by
  induction bs generalizing start acc with
  | nil => simp [walk_nil,assign]
  | cons b bs ih =>
    rw [List.map_cons] at hd
    rw [List.map_cons,walk_cons,put,fresh hd]
    change walk f (start+1) (table (acc ++ [(key b,f start)])) (bs.map reader) = _
    rw [ih (by simpa using hd),List.map_cons,assign,List.append_assoc]
    rfl

theorem write_map [BEq α] [LawfulBEq α]
    (reader : β → EvalRead) (key : β → α)
    (table : List (α × Cell) → DataEvalSlots)
    (put : ∀ acc b v, write (table acc) (reader b,v) =
      .ok (table (hashMapInsert (key b) v acc))) (bs : List β)
    (hd : (bs.map key).Nodup) :
    walk f start (table []) (bs.map reader) =
      .ok (table (assign f start (bs.map key))) :=
  writes reader key table put bs hd (acc := [])

end Allocation


#assert_axioms Allocation.column_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.columns_lawful [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.domain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.fresh [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.write_map [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
