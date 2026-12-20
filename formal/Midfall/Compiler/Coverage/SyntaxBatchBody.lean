import Midfall.Compiler.Coverage.SyntaxBatchBackward

/-! Composition of both inversion passes with the modular-exponentiation and return paths. -/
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


theorem finish (hf : Fits cell p q count) (hs : Saved cell h) :
    Runs key boundary fs (back p q count 0 suc modVal last) h endBody
      (fun _ k => Saved cell k) 48 := by
  obtain ⟨hl,hu,ha⟩ := hf.input (i := 1) (by omega)
  have hlo : boundary ≤ p := by have := hf.low; have := hf.space; omega
  have haway : Away cell p 32 := by
    have := hf.below
    have := hf.space
    exact .inl (by omega)
  apply Exec.thenExact (Exec.introOne (scale (x := "second_mptr") (modVal := modVal)
    hl hu rfl rfl rfl (by decide)))
  apply Exec.thenExact (Exec.introOne (scale (x := "first_mptr") (modVal := modVal)
    hlo (by omega) rfl rfl rfl (by decide)))
  apply Exec.thenExact (Exec.store (n := 2)
    (.var (v := .number (word p)) rfl (by decide)) (.var (v := .unknown) rfl (by decide))
    hlo (by omega) (by decide) (by decide))
  apply Exec.thenExact (Exec.store (n := 2)
    (.var (v := .number (word (p+32))) rfl (by decide)) (.var (v := .unknown) rfl (by decide))
    hl hu (by decide) (by decide))
  exact (Runs.nil ((hs.store haway _).store ha _)).cost (by decide)

theorem body (hf : Fits cell p q count) (hs : Saved cell h) :
    Steps cell key fs (params p q count suc modVal (.number 0) (.number 0)) h
      (Weights.Batch.body single (num gasN)) (fun _ k => Saved cell k) (count+200) := by
  simp only [Weights.Batch.body,List.append_assoc]
  apply prepared hf hs (by omega)
  apply Act.cons ((forward_run hf hs).weaken (fun _ _ h' => h') (by omega))
  rintro _ _ ⟨⟨gp,rfl⟩,hk⟩
  apply bridge hf hk (by omega)
  intro last
  apply fill hf hk (by omega)
  intro k hk
  apply invert hf hk (by omega)
  intro k hk
  apply Steps.of_runs
  apply Exec.cons ((backward_run hf hk).cost (by omega))
  rintro _ _ ⟨rfl,hk⟩
  exact (finish hf hk).cost (by omega)

#assert_axioms finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms body [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
