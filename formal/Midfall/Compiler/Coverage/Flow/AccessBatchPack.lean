import Midfall.Compiler.Coverage.Flow.AccessBatchCall

/-! Prove the accumulator preimage stores, hash range and zero-to-one challenge branch. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open YulSemantics (hoist)
open Permissions Syntax.Access
open Direct (num word)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

namespace ClosingAccess

variable {key : Option (List UInt8)} {fs parent : Funs} {xs ys : Vars} {h k : Heap}
    {x : String} {a c e : E} {b whole : Body} {v u : Value} {p q i j n m d : Nat}
    {post : Vars → Heap → Prop} {l : Final.Layout} {z : Batch.Layout}
    {plan : Vm.Plan}

def packed (z : Batch.Layout) (xs : Vars) : Vars :=
  ("batch_ptr",.number (word z.ptr)) :: xs

theorem packed_at : PointsTo z (packed z xs) := rfl

theorem pack (hw : BatchSpace z) :
    Runs key boundary fs xs h (Batch.pack z) (Keep (packed z xs)) 40 := by
  have ha := packed_at (z := z) (xs := xs)
  rw [Batch.pack]
  apply Exec.thenKeep (Exec.fixed (Atom.num z.ptr (by decide)))
  intro h
  apply Exec.thenKeep (Free.store (ha.read (d := 6) (by decide))
    (Atom.num _ (by decide)).free (by decide)
    (word_address hw.pack.1 (hw.pack.prefix (by decide)).2) (by decide))
  intro k
  have hp := hw.pack.inside (i := 32) (m := 32) (by decide)
  apply Exec.thenKeep (Free.store (ha.offset 32)
    (Atom.load (Atom.num z.digest (n := 2) (by decide)) (by decide) hw.digest.load
      (by decide)).free (by decide) (word_address hp.1 hp.2) (by decide))
  intro k
  apply Exec.thenKeep (move (ha.offset 64) (.num _ (by decide))
    (hw.pack.inside (by decide)) hw.pair.rhs (by decide) (by decide))
  intro k
  apply Exec.thenKeep (move (ha.offset 192) (.num _ (by decide))
    (hw.pack.inside (by decide)) hw.pair.lhs (by decide) (by decide))
  intro k
  apply Exec.thenKeep (move (ha.offset 320) (.num _ (by decide))
    (hw.pack.inside (by decide)) hw.rhs (by decide) (by decide))
  intro k
  exact (move (ha.offset 448) (.num _ (by decide))
    (hw.pack.inside (by decide)) hw.lhs (by decide) (d := 33) (by decide)).one (by decide)

theorem digest (hw : BatchSpace z) :
    Atom key boundary fs (packed z xs) h Batch.digestExpr .unknown 10 := by
  apply Atom.binary (packed_at.read (d := 4) (by decide)) (.num _ (by decide)) (by decide)
    _ (by decide)
  simp only [operate,opHash]
  exact ite_eq_left (hw.pack.range (by decide))

theorem nonzero (hl : Locals z xs) :
    Exec key boundary fs xs h
      (.cond (.builtin .iszero [.var Batch.alphaName]) [.assign [Batch.alphaName] (num 1)])
      (Held xs) 16 := by
  apply branch (Free.one (n := 4) rfl (.var hl.alpha (by decide)) (by decide) (by decide))
  apply Exec.block (after := Held xs) _ (fun _ _ h => h.restore)
  apply Exec.one _ (by decide)
  apply Exec.assign (Atom.num 1 (by decide))
  rintro _ _ ⟨rfl,_⟩
  exact Held.set (x := Batch.alphaName) (by decide)

theorem challenge (hw : BatchSpace z) (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) :
    Runs key boundary fs (packed z xs) h Batch.challenge
      (fun ys _ => Locals z ys ∧ keys ys = [Batch.alphaName,"batch_ptr"] ++ keys xs) 18 := by
  have ha : Free key boundary fs (packed z xs) h (.builtin .mod [Batch.digestExpr,.var "r"]) 16 :=
    Free.two rfl (digest hw).free (.var (List.mem_cons_of_mem _ hr) (by decide))
      (by decide) (by decide)
  obtain ⟨v,hv⟩ := ha
  have hl : Locals z ((Batch.alphaName,v)::packed z xs) :=
    ⟨rfl,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs),List.mem_cons_self⟩
  rw [Batch.challenge]
  apply Exec.thenExact (Exec.introOne hv)
  exact ((nonzero hl).one (by decide)).weaken (fun _ _ hy => ⟨hl.kept hy,hy.1⟩) le_rfl

#assert_axioms packed_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms pack [propext, Classical.choice, Quot.sound] native []
#assert_axioms digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms challenge [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
