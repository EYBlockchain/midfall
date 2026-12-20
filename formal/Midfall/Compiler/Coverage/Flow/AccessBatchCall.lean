import Midfall.Compiler.Coverage.Flow.AccessBatchKeep

/-! Both conditional staticcalls of each accumulated pairing argument have valid memory windows. -/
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

def PointsTo (z : Batch.Layout) (xs : Vars) : Prop :=
  get xs "batch_ptr" = some (.number (word z.ptr))

structure Locals (z : Batch.Layout) (xs : Vars) : Prop where
  ptr : PointsTo z xs
  success : "success" ∈ keys xs
  alpha : Batch.alphaName ∈ keys xs

theorem Locals.kept (ha : Locals z xs) (hb : Held xs ys h) : Locals z ys :=
  ⟨hb.2.trans ha.ptr,by rw [hb.1]; exact ha.success,by rw [hb.1]; exact ha.alpha⟩

theorem PointsTo.read (ha : PointsTo z xs) (hd : 1 ≤ d) :
    Atom key boundary fs xs h Batch.ptr (.number (word z.ptr)) d :=
  Atom.var ha hd

theorem PointsTo.offset (ha : PointsTo z xs) (i : Nat) :
    Atom key boundary fs xs h (Batch.offset i) (.number (word (z.ptr+i))) 6 :=
  Atom.plus (n := 2) (ha.read (by decide)) (.num _ (by decide)) (by decide) (by decide)

theorem request (hw : BatchSpace z) (hl : Locals z xs)
    (price addr : Nat) (hn : 0 < n) (hu : n ≤ 576)
    (ha : Atom key boundary ([]::fs) xs h a (.number (word p)) 6)
    (hp : Window p 128) (hd : 32 ≤ d) :
    Exec key boundary fs xs h (Batch.request price addr n a) (Held xs) d := by
  apply Exec.cost (d := 32) _ hd
  rw [Batch.request]
  apply branch (.var hl.success (by decide))
  apply Exec.block (after := Held xs) _ (fun _ _ h => h.restore)
  apply Exec.thenKeep (dispatch price addr (hl.ptr.read (by decide)) ha
    (hw.pack.prefix hu) hp hn (by decide) (by decide))
  intro k
  let ys := Permissions.set xs "success" .unknown
  have hh : Held xs ys k := Held.set (by decide)
  obtain ⟨v,hv⟩ := sizeFlag (fs := []::fs) (h := k) (key := key)
    (hl.kept hh).success 128 (d := 27) (by decide)
  apply Exec.one _ (by decide)
  exact (Exec.setOne hv).weaken (fun zs m ⟨hz,_⟩ => by
    rw [hz]; exact hh.trans (Held.set (by decide))) le_rfl

theorem mix (hw : BatchSpace z) (hl : Locals z xs) (hp : Window p 128) (hq : Window q 128) :
    Runs key boundary fs xs h (Batch.mix p q) (Held xs) 48 := by
  rw [Batch.mix]
  apply Exec.thenKeep (move (hl.ptr.read (by decide)) (.num _ (by decide))
    (hw.pack.prefix (by decide)) hp (by decide) (by decide))
  intro k
  apply Exec.thenKeep (Free.store (hl.ptr.offset 128) (.var hl.alpha (by decide)) (by decide)
    (word_address (hw.pack.inside (i := 128) (m := 32) (by decide)).1
      (hw.pack.inside (by decide)).2) (by decide))
  intro m
  apply Exec.cons (request hw hl 12000 12 (by decide) (by decide) (hl.ptr.read (by decide))
    (hw.pack.prefix (by decide)) (by decide))
  intro ys r hr
  have hy := hl.kept hr
  apply Exec.thenKeep (move (hy.ptr.offset 128) (.num _ (by decide))
    (hw.pack.inside (by decide)) hq (by decide) (by decide))
  intro a
  exact ((request hw hy 375 11 (by decide) (by decide) (.num _ (by decide)) hq
    (d := 43) (by decide)).one (by decide)).weaken (fun _ _ hz => hr.trans hz) le_rfl

#assert_axioms Locals.kept [propext, Classical.choice, Quot.sound] native []
#assert_axioms PointsTo.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms PointsTo.offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms request [propext, Classical.choice, Quot.sound] native []
#assert_axioms mix [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
