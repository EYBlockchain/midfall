import Midfall.Compiler.Coverage.SyntaxParserShape
import Midfall.Compiler.Coverage.SyntaxParserStage

/-! Type the prefix of the parser and the two optional commitment sweeps. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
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
  {n i j k : Nat} {z : Flow.Site}

theorem head (hu : n < 2^128) : Stage 1 3 (headRaw n) :=
  Stage.make (ys := ["proof_cptr","buf_len"])
    (seq_of_shape (d := 63) (head_shape hu) (by decide +kernel))
    (by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem advice (hu : n * 128 < 2^256) :
    Stage 3 4 (visitRaw "advice_walk" "ADVICE_COMMS_MPTR_BASE" n) :=
  Stage.make (ys := ["advice_walk"])
    (seq_of_shape (d := 63) (visit_shape _ _ hu) (by decide +kernel))
    (by kernel_rfl) (by decide +kernel) (by decide +kernel)

theorem theta : Stage 4 4 [squeezeRaw "THETA_MPTR"] :=
  Stage.make (ys := []) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem count (hu : n * 128 < 2^256) :
    Stage 4 5 (optionalRaw "lookup_m_walk" "LOOKUP_M_COMMS_MPTR_BASE" n) :=
  Stage.optional (i := 4) (j := 5) (q := (n != 0) = true)
    (Stage.make (ys := ["lookup_m_walk"])
      (seq_of_shape (d := 63) (visit_shape _ _ hu) (by decide +kernel))
      (by kernel_rfl) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem beta : Stage 5 5 [squeezeRaw "BETA_MPTR",squeezeRaw "GAMMA_MPTR"] :=
  Stage.make (ys := []) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)

theorem perm (hu : n * 128 < 2^256) :
    Stage 5 6 (optionalRaw "perm_z_walk" "PERM_Z_COMMS_MPTR_BASE" n) :=
  Stage.optional (i := 5) (j := 6) (q := (n != 0) = true)
    (Stage.make (ys := ["perm_z_walk"])
      (seq_of_shape (d := 63) (visit_shape _ _ hu) (by decide +kernel))
      (by kernel_rfl) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

#assert_axioms head [propext, Classical.choice, Quot.sound] native []
#assert_axioms advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms theta [propext, Classical.choice, Quot.sound] native []
#assert_axioms count [propext, Classical.choice, Quot.sound] native []
#assert_axioms beta [propext, Classical.choice, Quot.sound] native []
#assert_axioms perm [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
