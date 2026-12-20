import Midfall.Compiler.Backend.Format

/-!
Compositional expansion of the unchanged verifier constants template.
The linked key, embedded quotient and disabled accumulator switches are
those of the public profile. Any Direct declarations remain in order.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator Midfall.LoweringV2

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

def common (ctx : PartialCtx) : PartialCtx :=
  { ctx with
    expectedVkCodehash := some (ctx.expectedVkCodehash.getD 0)
    quotientExternal := none
    expectedHasAccumulator := false
    quotientDirect := none }

def tailText (ctx : PartialCtx) : String :=
  match ctx.quotientDirect with
  | some q => jinjaFor q.constants (fun line _ => "\n    " ++ line)
  | none => ""

theorem template (ctx : PartialCtx) (hk : ctx.expectedVkCodehash.isSome = true)
    (he : ctx.quotientExternal = none) (ha : ctx.expectedHasAccumulator = false) :
    renderConstants ctx = renderConstants (common ctx) ++ tailText ctx := by
  obtain ⟨key,hk⟩ := Option.isSome_iff_exists.mp hk
  delta renderConstants common tailText
  simp only [hk,he,ha,Option.getD_some,
    Bool.false_eq_true,ite_false,String.append_empty]
  rfl

def extraChars (ctx : PartialCtx) : Chars :=
  match ctx.quotientDirect with
  | some q => q.constants.zipIdx.flatMap fun p => ['\n',' ',' ',' ',' '] ++ p.1.toList
  | none => []

theorem extraChars_eq (ctx : PartialCtx) : (tailText ctx).toList = extraChars ctx := by
  unfold tailText extraChars
  cases ctx.quotientDirect <;> simp only [jinja_chars,String.toList_append,literalChars]

/-- Right-associated pieces avoid re-copying the prefix at each append. -/
def extend (s : String) (tail : Chars) : Chars := s.toList ++ tail

theorem extend_empty (s : String) : s.toList = extend s [] := (List.append_nil _).symm

theorem extend_append (x y : String) (t : Chars) :
    extend (x ++ y) t = extend x (extend y t) := by
  rw [extend,extend,extend,String.toList_append,List.append_assoc]

def commonChars (ctx : PartialCtx) : { cs : Chars // extend (renderConstants (common ctx)) [] = cs } :=
  ⟨_,by
    delta renderConstants common
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,
      decimal_chars,hex_eq,pad_eq,pointer_eq,literalChars]
    rfl⟩

def constants (ctx : PartialCtx) := (commonChars ctx).val ++ extraChars ctx

theorem constants_eq (ctx : PartialCtx) (hk : ctx.expectedVkCodehash.isSome = true)
    (he : ctx.quotientExternal = none) (ha : ctx.expectedHasAccumulator = false) :
    (renderConstants ctx).toList = constants ctx := by
  rw [template ctx hk he ha,String.toList_append,extraChars_eq,extend_empty,(commonChars ctx).property]
  rfl

#assert_axioms template [propext, Classical.choice, Quot.sound] native []
#assert_axioms constants_eq [propext, Classical.choice, Quot.sound] native []


theorem table_reduced (m : Model) (hk : (partialCtxOfVerifier m).expectedVkCodehash.isSome = true)
    (he : (partialCtxOfVerifier m).quotientExternal = none)
    (ha : (partialCtxOfVerifier m).expectedHasAccumulator = false) :
    constTableOf m = (table (constants (partialCtxOfVerifier m))).map quoted := by
  rw [table_eq,constants_eq _ hk he ha]

#assert_axioms table_reduced [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
