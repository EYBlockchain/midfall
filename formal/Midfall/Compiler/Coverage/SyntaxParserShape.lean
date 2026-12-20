import Midfall.Compiler.Coverage.SyntaxParserImage
import Midfall.Compiler.Coverage.SyntaxSeen

/-! Erase bounded parser literals without changing name, arity or scope checks. -/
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

theorem head_shape (hu : n < 2^128) :
    shape 64 (headRaw n) = shape 64 (headRaw 0) := by
  have hn : n < 2^256 := by omega
  have he : n*32 < 2^256 := by omega
  simp only [headRaw,Flow.common,Flow.publish,Flow.publicHead,ylet,yset,ycall,yblock,yfor,yop,ylit,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,
    lit_num hn,lit_num he]
  all_goals rfl

theorem walk_shape (x : String) (hu : n < 2^256) :
    shape 64 [g1WalkLoop x n] = shape 64 [g1WalkLoop x 0] := by
  simp only [g1WalkLoop,ylet,yfor,yop,ylit,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,lit_num hu]
  all_goals kernel_rfl

theorem visit_shape (x name : String) (hu : n * 128 < 2^256) :
    shape 64 (visitRaw x name n) = shape 64 (visitRaw x name 0) := by
  unfold visitRaw
  exact congrArg (fun ys => shapeStmt (shape 63) (ylet x (yvar name)) :: ys)
    (walk_shape x hu)

theorem field_shape (hu : n * 32 < 2^256) :
    shape 64 (fieldRaw n) = shape 64 (fieldRaw 0) := by
  simp only [fieldRaw,Flow.repeatAt,Flow.beginAt,yblock,ylet,yfor,yop,ylit,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,lit_num hu]
  all_goals kernel_rfl

theorem cut_shape (hu : n * 32 < 2^256) :
    shape 64 (cutRaw n) = shape 64 (cutRaw 0) := by
  simp only [cutRaw,Flow.repeatAt,Flow.beginAt,ylet,yfor,yop,ylit,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,lit_num hu]
  all_goals kernel_rfl

#assert_axioms head_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms walk_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms visit_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms field_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing.Transcript
