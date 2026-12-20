import Midfall.Compiler.Coverage.SyntaxEvalScope
import Midfall.Compiler.Evaluator.Generate

/-! Close the entire assembly block under the evaluator's actual constants. -/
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

open Typing Inline
variable {p : QuotientProgram} {replies : Qvm.Replies}

theorem close_guards (cs : Table) (a : Window) :
    mapRaw 64 cs (guards a) = guards a := by
  unfold guards
  induction List.range a.count with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,raw_cons,ih]
    rfl

theorem close_entry (l : Vm.Plan) (ext : QuotientExternal) (a : Window) :
    mapRaw 64 (constants l ext) (introBody a) = entry (ports l ext) a := by
  rw [introBody,raw_append,raw_append,close_guards]
  rfl

theorem close_finish (l : Vm.Plan) (ext : QuotientExternal) :
    mapRaw 64 (constants l ext) (emitFinish (ports l ext).count) = finish (ports l ext) := by
  rw [emitFinish,emitPack,copyWords,finish,copyWords]
  split <;> rfl

theorem close (h : Layout l ext)
    (hd : (ports l ext).Fits) (ha : (ports l ext).Contains a)
    (hc : Qvm.Certificate c p replies) :
    (console l ext a c).body =
      Evaluator.fallback (ports l ext) a (inlineContractConstants (constants l ext) (Solidity.vmNumerator c)) := by
  have ht := Qvm.program_ok hc.active hc.bounds hc.valid hc.pow
  have he := (h.entry hd ha).safe
  have hp := (h.core hc).safe
  have hb : Local ([] ++ (introBody a ++ Solidity.vmNumerator c).flatMap boundOf) := by
    rw [List.nil_append,List.flatMap_append]
    exact he.append hp
  have hl : Local ([] ++ (introBody a).flatMap boundOf) := by rw [List.nil_append];exact he
  rw [Parsed.body,console]
  change (inlineScan 64 (constants l ext) [] (raw a c (ports l ext).count)).blks = _
  rw [raw,inlineScan_append,inlineScan_append,
    raw_seq (γ := before) h.assigned rfl (intro_typing hd ha) (sh := []) rfl,
    raw_seq (γ := Qvm.root) h.supply rfl ht hl,raw_seq (γ := after) h.assigned rfl (finish_typing hd.count) hb,
    close_entry,close_finish,mapSeq_eq (γ := Qvm.root) h.supply rfl ht]
  rfl

#assert_axioms close [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
