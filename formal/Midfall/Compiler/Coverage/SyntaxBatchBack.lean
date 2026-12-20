import Midfall.Compiler.Coverage.SyntaxBatchInvert

/-! One backward step reads the previous partial product, writes a word, and decrements both pointers. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Weights.Batch (beginBody forward forwardTest forwardBody bridgeBody stores
  invertBody backward backwardTest backwardBody endBody)
open Early
variable {cell : Cell} {count gasN : Nat} {suc gp last modVal : Value} {single : Body}


theorem scale (hp : boundary ≤ p) (hu : p + 32 ≤ 2^256)
    (hx : get xs x = some (.number (word p))) (ha : get xs "all_inv" = some .unknown)
    (hr : get xs "r" = some modVal) (hd : 16 ≤ d) :
    Atom key boundary fs xs h
      (.builtin .mulmod [.var "all_inv",.builtin .mload [.var x],.var "r"]) .unknown d :=
  Free.modular (n := 12) (.inl rfl) (Atom.var ha (by decide)).free
    ((Atom.var hx (n := 2) (by decide)).wordLoad hp hu (by decide) (by decide)).free
    (Atom.var hr (by decide)).free (by decide) (by omega)

theorem unwind (hf : Fits cell p q count) (hi : i < count) :
    Exec key boundary fs (back p q count (i+1) suc modVal last) h
      (.block backwardBody)
      (Exact (back p q count i suc modVal last) (forget h (p+32*(i+2)) 32)) 48 := by
  obtain ⟨hl,hu,_⟩ := hf.input (i := i+2) (by omega)
  obtain ⟨hl',hu',_⟩ := hf.scratch hi.le
  have hh : q + 32*(i+1)-32 = q+32*i := by omega
  have hq : 32 ≤ q+32*i := le_trans (by decide : 32 ≤ boundary) hl'
  apply Exec.block (after := Exact
    (("inv",.unknown)::back p q count i suc modVal last) (forget h (p+32*(i+2)) 32))
  · apply Exec.thenExact (Exec.introOne (scale (x := "gp_mptr") (modVal := modVal)
      hl' (by omega) (by rw [← hh]; rfl) rfl rfl (by decide)))
    apply Exec.thenExact (Exec.setOne (scale (x := "mptr") (modVal := modVal)
      hl hu rfl rfl rfl (by decide)))
    apply Exec.thenExact (Exec.store (n := 2)
      (.var (v := .number (word (p+32*(i+2)))) rfl (by decide))
      (.var (v := .unknown) rfl (by decide)) hl hu (by decide) (by decide))
    apply Exec.thenExact (Exec.setOne (Atom.minus (n := 2)
      (.var (v := .number (word (p+32*(i+2)))) rfl (by decide))
      (.num 32 (by decide)) (by decide) (by omega) (by omega) (by decide)))
    apply Exec.thenExact (Exec.setOne (Atom.minus (n := 2)
      (.var (v := .number (word (q+32*i))) (by rw [← hh]; rfl) (by decide))
      (.num 32 (by decide)) (by decide) hq (by omega) (by decide)))
    apply Runs.cost (m := 1) _ (by decide)
    apply Runs.nil
    rw [show p + 32*(i+2)-32 = p+32*(i+1) by omega]
    exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

#assert_axioms scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms unwind [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
