import Midfall.Compiler.Coverage.SyntaxEvalRead
import Midfall.Compiler.Coverage.SyntaxTemplate
import Midfall.Compiler.Coverage.SyntaxChunks
import Midfall.Compiler.Evaluator.Generate

/-! Type the guarded input and output loops at every stream length. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Eval

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (cAddr)
open Evaluator
open Scope.Grammar (body statement declaration braces)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {l : Vm.Plan} {ext : QuotientExternal} {o : CertOut} {q : PlannedQuotient}
  {a : Window} {d : Ports} {c : PartialCtx}

open Typing GenAst
open Direct (num)

def before : Ctx :=
  ⟨[], Qvm.signatures, [], ["fallback","Halo2QuotientEvaluator"],false,false,false⟩

def after : Ctx := {before with vars := ["r"]}

def blank : Body := [guardZero (.builtin .eq [.builtin .mload [num 0],num 0])]

theorem guard_typing (hd : d.Fits) (ha : d.Contains a) {i : Nat} (hi : i < a.count) :
    seq 63 labels before [guardWord a i] = true := by
  apply seq_of_shape (c := blank) _ (by decide +kernel)
  have hb := (hd.word_in_frame ha hi).2
  have hp : a.base + 32 * i < 2^256 := by omega
  have hv := BitVec.isLt (a.atWord i)
  simp only [guardWord,guardZero,blank,num,shape_cons,shape_nil,shapeStmt,reduced,
    List.map_cons,List.map_nil,lit_num hp,lit_num hv]
  all_goals rfl

theorem guard_series (a : Window) (is : List Nat) :
    declared (is.map (guardWord a)) = [] ∧ prototypes (is.map (guardWord a)) = [] := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    rw [List.map_cons,← List.singleton_append,declared_append,prototypes_append,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem guards_typing (hd : d.Fits) (ha : d.Contains a) :
    seq 63 labels before (guards a) = true := by
  suffices ∀ is : List Nat, (∀ i ∈ is, i < a.count) →
      seq 63 labels before (is.map (guardWord a)) = true from
    this _ (fun _ hi => List.mem_range.mp hi)
  intro is
  induction is with
  | nil => intro; rfl
  | cons i is ih =>
    intro hi
    rw [List.map_cons,← List.singleton_append,seq_append,Bool.and_eq_true]
    exact ⟨guard_typing hd ha (hi i (by simp)),ih (fun j hj => hi j (by simp [hj]))⟩

theorem intro_typing (hd : d.Fits) (ha : d.Contains a) :
    seq 63 labels before (introBody a) = true := by
  rw [introBody,seq_append,seq_append,Bool.and_eq_true,Bool.and_eq_true,
    afterAll_append,guards,after_none _ (guard_series a _).1]
  exact ⟨⟨by decide +kernel,guards_typing hd ha⟩,by decide +kernel⟩

theorem intro_decl (a : Window) :
    declared (introBody a) = ["r"] ∧ prototypes (introBody a) = [] := by
  rw [introBody,declared_append,declared_append,prototypes_append,prototypes_append,
    guards,(guard_series a _).1,(guard_series a _).2]
  exact ⟨rfl,rfl⟩

def examplePack : Body := [.forLoop init (test 0) next
    [copyOne (compact output) (yop .add [yvar "SELECTOR_ACC_MPTR",idx])]]

theorem pack_typing {n : Nat} (hn : n < 2^256) : seq 63 labels after (emitPack n) = true := by
  rw [emitPack,copyWords]
  split
  · rfl
  · apply seq_of_shape (c := examplePack) _ (by decide +kernel)
    simp only [examplePack,test,num,shape_cons,shape_nil,shapeStmt,reduced,
      List.map_cons,List.map_nil,lit_num hn]
    all_goals rfl

theorem pack_decl (n : Nat) :
    declared (emitPack n) = [] ∧ prototypes (emitPack n) = [] := by
  rw [emitPack,copyWords]
  split <;> exact ⟨rfl,rfl⟩

theorem finish_typing {n : Nat} (hn : n < 2^256) :
    seq 63 labels after (emitFinish n) = true := by
  rw [emitFinish,seq_append,seq_append,Bool.and_eq_true,Bool.and_eq_true,
    afterAll_append,after_none _ (pack_decl _).1]
  exact ⟨⟨by decide +kernel,pack_typing hn⟩,by decide +kernel⟩

theorem finish_decl (n : Nat) : prototypes (emitFinish n) = [] := by
  rw [emitFinish,prototypes_append,prototypes_append,(pack_decl n).2]
  rfl

#assert_axioms intro_typing [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_typing [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
