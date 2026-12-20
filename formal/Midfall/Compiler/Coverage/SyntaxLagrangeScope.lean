import Midfall.Compiler.Coverage.SyntaxLagrangeShape
import Midfall.Compiler.Coverage.SyntaxParserTail
import Midfall.Compiler.Coverage.SyntaxLoadScope
import Midfall.Compiler.Coverage.SyntaxTranscriptSig

/-! The same scope proof covers both the initial source and its release Lagrange replacement. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing
open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open GenAst
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
variable {cs : Table} {a xs ys hs : Names} {γ δ : Ctx} {b f : Body}
  {p : Decider.Shell.Pin} {c : Bool} {extra : Prototypes}
  {n i j k m : Nat} {z : Flow.Site} {pv : PlanView}

def lag (repaired : Bool) (pv : PlanView) :=
  if repaired then Weights.emit pv else emitLagrange pv

theorem lag_ok (u : Patch.Fits pv.k pv.numInstances pv.numNegLagranges) (repaired : Bool) :
    seq 63 common (seen beforeLagrange) (lag repaired pv) = true := by
  cases repaired with
  | false => exact seq_of_shape (d := 63) (original_shape u) (by decide +kernel)
  | true => exact seq_of_shape (d := 63) (updated_shape u) (by decide +kernel)

def startup (ctx : PartialCtx) (c repaired : Bool) (pv : PlanView) :=
  Load.code ctx c ++ emitTranscriptParser pv ++ lag repaired pv

variable {ctx : PartialCtx} {repaired : Bool}

theorem prior_space (c : Bool) : Transcript.Space 1 (prior c) := by
  cases c <;> constructor <;> decide +kernel

theorem startup_sig (ctx : PartialCtx) (c repaired : Bool) (pv : PlanView) :
    prototypes (startup ctx c repaired pv) = [] := by
  rw [startup,prototypes_append,prototypes_append,load_sig,transcript_sig]
  cases repaired <;> kernel_rfl

theorem startup_decls (ctx : PartialCtx) (c repaired : Bool) (u : Parser.Fits z)
    (ht : Flow.Taken z pv) : declared (startup ctx c repaired pv) ⊆ walked := by
  have hp := ((Transcript.parser u ht).scope (prior_space c)).2
  rw [startup,declared_append,declared_append,load_decls]
  have hw : declared (lag repaired pv) = ["lagrange_precompile_failed"] :=
    by cases repaired <;> kernel_rfl
  rw [hw]
  intro x hx
  rcases List.mem_append.mp hx with hm|hm
  · exact (show ["lagrange_precompile_failed"] ⊆ walked by decide +kernel) hm
  · exact lagrange_subset (hp hm)

theorem startup_ok (h : Supply common cs) (he : Optional extra)
    (p : Decider.Shell.Pin) (c repaired : Bool) (f : Load.Fits ctx)
    (u : Parser.Fits z) (ht : Flow.Taken z pv)
    (w : Patch.Fits pv.k pv.numInstances pv.numNegLagranges) :
    Chunk (frame cs p c extra active) (startup ctx c repaired pv) := by
  have hx := prior_space c
  have hp := Transcript.parser u ht
  apply Chunk.append
  · apply (load_ok h he p c f).append
    rw [after_frame,load_decls]
    exact hp.chunk h he hx
  · rw [after_frame,declared_append,load_decls]
    exact Chunk.of_seq (bridge_seen h p c he lagrange_locals (hp.scope hx).2) (lag_ok w repaired)

#assert_axioms lag_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms prior_space [propext, Classical.choice, Quot.sound] native []
#assert_axioms startup_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms startup_decls [propext, Classical.choice, Quot.sound] native []
#assert_axioms startup_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
