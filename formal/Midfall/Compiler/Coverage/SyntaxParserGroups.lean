import Midfall.Compiler.Coverage.SyntaxParserHead
import Midfall.Compiler.Coverage.SyntaxParserBounds

/-! Repeated lookup groups need the same two names at each row. -/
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

open WirePlan (Row)

def rowAt (n : Nat) := [g1WalkLoop "lookup_helper_walk" n] ++ g1WalkBody "lookup_z_walk"

theorem row_shape (hu : n < 2^256) : shape 64 (rowAt n) = shape 64 (rowAt 0) := by
  simp only [rowAt,shape_append,walk_shape _ hu]

def reading := (env 6).afterAll Parser.rowStart

theorem row_ok (hu : n < 2^256) : seq 63 common reading (rowAt n) = true :=
  seq_of_shape (d := 63) (row_shape hu) (by decide +kernel)

theorem rows_ok {rs : List Row} (hr : Parser.RowBounds rs) :
    seq 63 common reading (rs.map rowRaw).flatten = true := by
  induction rs with
  | nil => rfl
  | cons w rs ih =>
    rw [List.map_cons,List.flatten_cons,seq_append,after_none _ (by kernel_rfl)]
    exact Bool.and_eq_true_iff.mpr ⟨row_ok (hr w List.mem_cons_self),
      ih (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))⟩

theorem row_decls (rs : List Row) : declared (rs.map rowRaw).flatten = [] := by
  induction rs with
  | nil => rfl
  | cons w rs ih =>
    rw [List.map_cons,List.flatten_cons,declared_append,ih]
    kernel_rfl

theorem groups {rs : List Row} (hr : Parser.RowBounds rs) (n : Nat) :
    Stage 6 8 (lookRaw rs n) := by
  apply Stage.optional (i := 6) (j := 8) (q := (n != 0) = true)
  · apply Stage.make (ys := ["lookup_z_walk","lookup_helper_walk"])
    · rw [seq_append, Bool.and_eq_true]
      exact ⟨by decide +kernel,rows_ok hr⟩
    · rw [declared_append,row_decls]
      kernel_rfl
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

#assert_axioms row_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms row_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms rows_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms row_decls [propext, Classical.choice, Quot.sound] native []
#assert_axioms groups [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
