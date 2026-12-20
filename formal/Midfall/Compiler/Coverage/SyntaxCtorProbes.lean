import Midfall.Compiler.Coverage.SyntaxCtorWide

/-! Both final constructor probes pass even when static calls yield unknown results. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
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

open Constructor
open Direct (num word)
variable {l : Constructor.Layout}
theorem probe_call {p : Probe} {pos : Nat} (src : get (ready l) p.src = some (.number (word pos)))
    (hout : p.out = none) (hr : Range boundary (word pos).toNat (word (p.length l)).toNat)
    (ht : Range boundary 4096 (word p.size).toNat) :
    Eval key boundary fs (ready l) h (p.call l) Single 18 := by
  rw [Probe.call,hout]
  refine Eval.weaken
    (Eval.staticcall (Atom.num (p.gas l) (n := 5) (by decide)) (.num p.target (by decide))
      (.var src (by decide)) (.num _ (by decide))
      (.var (x := "scratch") (v := .number 4096) rfl (by decide))
      (.num _ (by decide)) (by decide) hr ht (d := 18) (by decide))
    (fun _ _ h' => ⟨_,h'.1⟩) le_rfl

theorem probe_run {p : Probe} {t : Test} (hp : p.test = some t)
    (hc : Eval key boundary fs (ready l) h (p.call l) Single 18)
    (ht : ∀ k, Free key boundary fs (ready l) k t.emit 20) :
    Runs key boundary fs (ready l) h (p.code l) (Keep (ready l)) 28 := by
  simp only [Probe.code,hp]
  apply Exec.thenKeep
  · exact Exec.reject ((Eval.one (op := .iszero) rfl hc (by decide)).cost (by decide))
      (fun _ => Exec.abort (by decide))
  intro m
  apply Exec.thenKeep
  · exact Exec.reject ((size_check p.size).single.cost (by decide)) (fun _ => Exec.abort (by decide))
  intro k
  exact ((Exec.reject ((ht k).single) (fun _ => Exec.abort (by decide))).one (by decide)).cost
    (by decide)

theorem wide_run (hl : l.Fits) :
    Runs key boundary fs (ready l) h (Probe.wide.code l) (Keep (ready l)) 28 := by
  have hw : boundary ≤ l.wide := le_trans (show boundary ≤ 4096+800 by decide) hl.2.1
  have hc : l.wide < 2^256 := by
    obtain ⟨hp,_,hh,_⟩ := hl
    simp only [Constructor.Layout.width,Constructor.Layout.words] at hh
    omega
  have hs : Range boundary l.wide (Probe.wide.length l) := .inr (.inr ⟨hw,hl.2.2.1⟩)
  exact probe_run (t := zero4) rfl (probe_call (pos := l.wide) rfl rfl
    (word_range hs hc (wide_size hl)) (by decide +kernel)) (fun _ => wide_result)

theorem identity_run :
    Runs key boundary fs (ready l) h (Probe.identity.code l) (Keep (ready l)) 28 :=
  probe_run (t := .iszero (.eq (.read none) (.lit 1))) rfl (probe_call (pos := 4096) rfl rfl
    (by change Range boundary (word 4096).toNat (word 768).toNat; decide +kernel) (by decide +kernel)) (fun _ => identity_result)

#assert_axioms probe_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms probe_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms identity_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
