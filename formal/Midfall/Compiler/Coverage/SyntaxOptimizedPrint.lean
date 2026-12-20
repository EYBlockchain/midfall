import Midfall.Compiler.Coverage.SyntaxOptimized
import Midfall.Compiler.Coverage.SyntaxMapEmpty
import Midfall.Compiler.Coverage.SyntaxLiteralDirect

/-! Closed optimized programs preserve their printed source and introduce no names at top level. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}

open Optimized
open Scope.Grammar (body)
variable {db : Direct.Build} {extra : Prototypes} {p : Decider.Shell.Pin} {c : Bool}

theorem OptimizedScope.primeWord (h : OptimizedScope db b) :
    Writes.Fits treeLimit (primeWrite db) :=
  ⟨h.prime,trivial,by change 1 ≤ treeLimit; decide +kernel⟩

theorem OptimizedScope.typed (h : OptimizedScope db b) :
    seq 63 [] optimizerScope (program db b) = true := by
  rw [program,seq,spine,typed_store _ _ _ h.primeWord,spine,spine,Bool.true_and,Bool.and_true]
  exact h.scope

theorem OptimizedScope.roundtrip (h : OptimizedScope db b) :
    Roundtrip (program db b) := by
  apply Typing.roundtrip (γ := optimizerScope) (cs := []) (a := []) (d := 64)
    (by decide +kernel) (by decide +kernel) (by exact ⟨by simp,by simp⟩)
  rw [region_eq]
  exact ⟨by change Free optimizerScope []; decide +kernel,h.typed⟩

theorem OptimizedScope.printed (h : OptimizedScope db b) :
    Piece (Direct.indent ((YulSemantics.ppStmts opName 0 (program db b)).splitOn "\n")).toList
      (body (program db b)) :=
  h.roundtrip.indent

theorem OptimizedScope.closed (h : OptimizedScope db b) (ha : Supply a cs) :
    Inline.inlineContractConstants cs (program db b) = program db b :=
  identity_inline (γ := optimizerScope) ha rfl h.typed

theorem optimizer_bridge (ha : Supply a cs) (p : Decider.Shell.Pin) (c : Bool)
    (he : Optional extra) (hx : xs ⊆ walked) :
    Bridge [] optimizerScope (frame cs p c extra (xs ++ active)) := by
  have hm := bridge_main ha p c he hx
  refine ⟨ha.sub (List.nil_subset _),hm.locals,List.nil_subset _,?_,?_,rfl,rfl,rfl⟩
  · intro x hx hu
    simpa only [optimizerScope,Ctx.used,List.map_nil,List.nil_append,List.append_nil] using
      hm.used x hx hu
  · intro f k hk
    cases hk

theorem OptimizedScope.chunk (h : OptimizedScope db b) (ha : Supply a cs)
    (he : Optional extra) (hx : xs ⊆ walked) :
    Chunk (frame cs p c extra (xs ++ active)) (program db b) :=
  Chunk.of_seq (optimizer_bridge ha p c he hx) h.typed


#assert_axioms OptimizedScope.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms OptimizedScope.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms OptimizedScope.chunk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
