import Midfall.Compiler.Coverage.Flow.AccessLinearLoop

/-! One input read and two output writes in the common linearization block. -/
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

theorem linFront (hp : Window p 32) (n : Nat) :
    Runs key boundary fs xs h (Linear.front (num p) n)
      (Exact (linRegs xs n (read key h (word p).toNat) (.number (word 1))
        (read key h (word p).toNat)) h) 32 := by
  unfold Linear.front
  apply Exec.thenExact (Exec.introOne (Atom.load (n := 2) (.num p (by decide)) (by decide)
    hp.load (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.num n (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.var (v := read key h (word p).toNat) rfl (by decide)))
  exact (Exec.introOne (Atom.num 1 (by decide))).one (by decide)

theorem linMinus (ha : "r" ∈ keys xs) (hb : "x_pow_2i" ∈ keys xs) (hd : 16 ≤ d) :
    Free key boundary fs xs h (.builtin .addmod [.lit (.number 1),
      .builtin .sub [.var "r",.var "x_pow_2i"],.var "r"]) d := by
  exact Free.three (n := 12) (.inl rfl) (Atom.num 1 (by decide)).free
    (Free.two (n := 2) rfl (.var ha (by decide)) (.var hb (by decide)) (by decide) (by decide))
    (.var ha (by decide)) (by decide) hd

def linExit : Names := ["one_minus_x_n","x_split"] ++ linNames

theorem linBack (hq : Window q 64) (hr : "r" ∈ keys xs) (hy : keys ys = linNames ++ keys xs) :
    Runs key boundary fs ys h (Linear.back (num q) (.var "r"))
      (fun zs _ => keys zs = linExit ++ keys xs) 60 := by
  have ha : "x_pow_2i_minus1" ∈ keys ys := by rw [hy]; simp [linNames]
  obtain ⟨v,hv⟩ := get_of_key ha
  have hz : keys (("x_split",v)::ys) = "x_split" :: (linNames ++ keys xs) :=
    congrArg (List.cons "x_split") hy
  obtain ⟨u,hu⟩ := linMinus (key := key) (fs := fs) (h := h) (xs := ("x_split",v)::ys)
    (by rw [hz]; simp [linNames,hr]) (by rw [hz]; simp [linNames]) (d := 57) (by decide)
  have he : Window q 32 := hq.prefix (by decide)
  have hf : Window (q+32) 32 := hq.inside (by decide)
  unfold Linear.back
  apply Exec.thenExact (Exec.introOne (Atom.var hv (by decide)))
  apply Exec.thenExact (Exec.introOne hu)
  apply Exec.thenKeep (Free.store (n := 8) (.num q (by decide))
    (.var (by simp [keys]) (by decide)) (by decide) (word_address he.1 he.2) (by decide))
  intro k
  apply Exec.thenKeep (Free.store (n := 8)
    (Atom.plus (n := 2) (.num q (by decide)) (.num 32 (by decide)) (by decide) (by decide))
    (.var (by simp [keys]) (by decide)) (by decide) (word_address hf.1 hf.2) (by decide))
  intro m
  exact (Runs.nil (congrArg (List.cons "one_minus_x_n") hz)).cost (by decide)

theorem linear (hp : Window p 32) (hq : Window q 64) (hr : "r" ∈ keys xs) (hn : n < 64) :
    Exec key boundary fs xs h (.block (Linear.code (num p) (num q) (.var "r") n))
      (Same xs) 131 := by
  apply Syntax.Access.block (zs := linExit)
  rw [Linear.code,List.append_assoc,List.singleton_append]
  apply Runs.append (linFront hp n) (m := 102) _ (by decide)
    (by change 4 + 102 ≤ 130; decide)
  rintro _ _ ⟨rfl,rfl⟩
  apply Exec.cons (linLoop hr hn)
  intro ys k hy
  exact (linBack hq hr hy).cost (by decide)

#assert_axioms linFront [propext, Classical.choice, Quot.sound] native []
#assert_axioms linMinus [propext, Classical.choice, Quot.sound] native []
#assert_axioms linBack [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
