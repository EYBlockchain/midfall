import Midfall.Compiler.Coverage.SyntaxParserGroups
import Midfall.Compiler.Coverage.Flow.Model

/-! The whole parsed transcript is well scoped, including optional and repeated sweeps. -/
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

theorem trash (hu : n * 128 < 2^256) :
    Stage 8 9 (optionalRaw "trashcan_walk" "TRASHCAN_COMMS_MPTR_BASE" n) :=
  Stage.optional (i := 8) (j := 9) (q := (n != 0) = true)
    (Stage.make (ys := ["trashcan_walk"])
      (seq_of_shape (d := 63) (visit_shape _ _ hu) (by decide +kernel))
      (by kernel_rfl) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem begin_ok (u : Parser.Fits z) : Stage 3 9 z.beginRaw := by
  have t : Stage 8 8 [squeezeRaw "TRASH_CHALLENGE_MPTR"] :=
    Stage.make (ys := []) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  have y : Stage 9 9 [squeezeRaw "Y_MPTR"] :=
    Stage.make (ys := []) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  exact ((((((((advice u.advice).join theta).join (count u.multiplicities)).join beta).join
    (perm u.perm)).join (groups u.rows _)).join t).join (trash u.trash)).join y

theorem second_ok (u : Parser.Fits z) : Stage 9 10 z.secondRaw := by
  have q : Stage 9 10 (visitRaw "quotient_walk" "QUOTIENT_LIMB_COMMS_MPTR_BASE" z.s.quotient) :=
    Stage.make (ys := ["quotient_walk"])
      (seq_of_shape (d := 63) (visit_shape _ _ u.quotient) (by decide +kernel))
      (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have x : Stage 10 10 [squeezeRaw "X_MPTR"] :=
    Stage.make (ys := []) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  have f : Stage 10 10 (fieldRaw z.s.evals.length) :=
    Stage.make (ys := []) (seq_of_shape (d := 63) (field_shape u.evals) (by decide +kernel))
      (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  exact (q.join x).join f

theorem last_ok (u : Parser.Fits z) : Stage 10 10 z.lastRaw := by
  have a : Stage 10 10
      ([squeezeRaw "X1_MPTR",squeezeRaw "X2_MPTR"] ++ g1AbsorbCopy "F_COM_MPTR") :=
    Stage.make (ys := []) (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have cut : Stage 10 10 (cutRaw z.k) :=
    Stage.make (ys := []) (seq_of_shape (d := 63) (cut_shape u.qevals) (by decide +kernel))
      (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  have pi : Stage 10 10 (g1AbsorbCopy "PI_MPTR") :=
    Stage.make (ys := []) (by decide +kernel) (by kernel_rfl) (by decide +kernel) (by decide +kernel)
  exact (a.join cut).join pi

theorem parser {pv : PlanView} (u : Parser.Fits z) (ht : Flow.Taken z pv) :
    Stage 1 10 (emitTranscriptParser pv) := by
  have e : Stage 10 10 endRaw :=
    Stage.make (ys := []) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
  rw [ht.raw_eq,z.raw_eq]
  exact (head u.instances).join (((begin_ok u).join ((second_ok u).join (last_ok u))).join e)

#assert_axioms trash [propext, Classical.choice, Quot.sound] native []
#assert_axioms begin_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms second_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms last_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms parser [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
