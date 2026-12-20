import Midfall.Compiler.Coverage.Flow.Raw

/-! Constant inlining at the parser sites, with explicit local scopes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open Source (Table)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)

variable {z : Site} {cs : Table} {x : String} {a b c d : Block}

def mismatch : Block := [yexpr (ycall "fail" [ylit 0x1b99e37c])]

theorem headClosed (h : Hits z cs) :
    Closing cs (headRaw z.n) (introCode z.v z.pc z.stop z.n) := by
  constructor
  · kernel_rfl
  ·
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      headRaw,common,committed,publish,publicHead,publicTest,publicPost,publicBody,scalarGuard,
      errorRaw,in_range,yop,yvar,ylet,yexpr,yfor,ycall,yset,yblock,yif,h.proof,h.vkDigest,h.ins,
      h.badScalar,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,Option.map_some,
      List.map_cons,List.map_nil,h.keys.none]
    kernel_rfl

theorem endClosed (h : Hits z cs) :
    Closing cs endRaw (closeCode z.stop mismatch) := by
  constructor
  · kernel_rfl
  ·
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      endRaw,scalarGuard,errorRaw,yop,yvar,yexpr,ycall,yif,h.stop,h.badScalar,h.badShape,scan_cons,
      scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,List.map_cons,
      List.map_nil,h.keys.none]
    kernel_rfl

theorem squeezeClosed (h : Hits z cs) {n : Nat} (hl : cs.lookup x = some n) :
    Closing cs [squeezeRaw x] [squeezeTo n] := by
  constructor
  · kernel_rfl
  ·
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      squeezeRaw,yvar,ycall,yset,hl,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_call,
      List.map_cons,List.map_nil,h.keys.none]
    kernel_rfl

theorem copyClosed (h : Hits z cs) {n : Nat} (hl : cs.lookup x = some n) :
    Closing cs (g1AbsorbCopy x) (absorbCopy n) := by
  have hb : x ≠ "buf_len" := by
    intro he
    subst x
    rw [h.keys.none (by kernel_rfl)] at hl
    contradiction
  have he : seek ["buf_len"] x (some n) = ylit n := by
    simp [seek,Inline.shadowed,hb.symm]
  constructor
  · kernel_rfl
  ·
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      g1AbsorbCopy,he,boundOf,List.nil_append,yvar,ycall,yset,yop,yexpr,hl,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,
      expr_call,List.map_cons,List.map_nil,h.keys.none]
    kernel_rfl

theorem fieldClosed (h : Hits z cs) (k : Nat) :
    Closing cs (fieldRaw k) [readFields z.evals k] := by
  constructor
  · kernel_rfl
  · rw [fieldRaw,Nat.mul_comm k]
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      repeatAt,beginAt,testEnd,evalRaw,Bool.false_eq_true,ite_false,List.cons_append,
      List.nil_append,scalarGuard,errorRaw,in_range,common,yop,yvar,ylet,yexpr,yfor,ycall,yset,
      yblock,yif,h.reversedEvals,h.badScalar,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,
      expr_call,Option.map_some,List.map_cons,List.map_nil,h.keys.none]
    kernel_rfl

theorem cutClosed (h : Hits z cs) (k : Nat) :
    Closing cs (cutRaw k) (cutAt (z.t+256) (z.t+6432) ++
      [repeatAt (32*k) (fieldBody true),squeezeTo (z.t+288)]) := by
  constructor
  · kernel_rfl
  · rw [cutRaw,Nat.mul_comm k]
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      repeatAt,beginAt,testEnd,evalRaw,ite_true,List.cons_append,List.nil_append,scalarGuard,
      errorRaw,in_range,common,squeezeRaw,yop,yvar,ylet,yexpr,yfor,ycall,yset,yif,h.x3,h.x4,
      h.qEvalCptr,h.badScalar,scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,
      Option.map_some,List.map_cons,List.map_nil,h.keys.none]
    kernel_rfl

#assert_axioms cutClosed [propext, Classical.choice, Quot.sound] native []

theorem lookupClosed (h : Hits z cs) :
    Closing cs
      [ ylet "lookup_helper_walk" (yvar "LOOKUP_HELPER_COMMS_MPTR_BASE")
      , ylet "lookup_z_walk" (yvar "LOOKUP_Z_COMMS_MPTR_BASE") ]
      [ ylet "lookup_helper_walk" (ylit z.helper),ylet "lookup_z_walk" (ylit z.prod) ] := by
  constructor
  · kernel_rfl
  ·
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      ylet,yvar,h.lookupHelper,h.lookupZ,scan_cons,scan_nil,inlineStmtStep,expr_var,
      Option.map_some]
    kernel_rfl

theorem rowClosed (h : Hits z cs) (j p n : Nat) :
    Closing cs (rowRaw (WirePlan.row j p n))
      ([g1WalkLoop "lookup_helper_walk" (128*n)] ++ g1WalkBody "lookup_z_walk") := by
  constructor
  · kernel_rfl
  · have hs : (WirePlan.row j p n).helpers.byteLen = 128*n := by
      change n*128 = _
      rw [Nat.mul_comm]
    rw [rowRaw,hs]
    simp (disch := decide +kernel) only [inlineContractConstants,Inline.inlineContractConstantsAt,
      g1WalkLoop,g1WalkBody,List.cons_append,List.nil_append,yop,yvar,ylet,yexpr,yfor,ycall,yset,
      scan_cons,scan_nil,inlineStmtStep,expr_var,expr_op,expr_call,Option.map_some,List.map_cons,
      List.map_nil,h.keys.none]
    rfl

theorem rowsClosed (h : Hits z cs) (pairs : List (Nat × Nat)) (p : Nat) :
    Closing cs (((WirePlan.rows pairs p).map rowRaw).flatten) (lookupBody (pairs.map Prod.snd)) := by
  induction pairs generalizing p with
  | nil => exact Closing.nil
  | cons pair pairs ih =>
    rcases pair with ⟨j,n⟩
    rw [WirePlan.rows,List.map_cons,List.flatten_cons,List.map_cons,lookupBody]
    exact (rowClosed h j p n).append (ih _) h.keys

theorem lookClosed (h : Hits z cs) :
    Closing cs (lookRaw z.offsets.lookups (helpers z.s.chunks))
      (lookups z.helper z.prod z.s.chunks) := by
  apply Closing.optional
  apply Closing.append (lookupClosed h) _ h.keys
  have hr := rowsClosed h z.s.indexed (WirePlan.startLookups z.s z.pc)
  rw [z.s.indexed_snd] at hr
  exact hr

#assert_axioms lookClosed [propext, Classical.choice, Quot.sound] native []

namespace Hits
variable (h : Hits z cs)
include h

theorem beginClosed : Closing cs z.beginRaw z.first := by
  have g : Closing cs [squeezeRaw "BETA_MPTR",squeezeRaw "GAMMA_MPTR"]
      [squeezeTo (z.t+32),squeezeTo (z.t+64)] :=
    (squeezeClosed h h.beta).append (squeezeClosed h h.gamma) h.keys
  unfold Site.beginRaw Site.first
  repeat' apply Closing.append _ _ h.keys
  · exact close_visit h.keys (x := "advice_walk") (by kernel_rfl) h.advice _
  · exact squeezeClosed h h.theta
  · apply Closing.optional
    exact close_visit h.keys (x := "lookup_m_walk") (by kernel_rfl) h.lookupM _
  · exact g
  · apply Closing.optional
    exact close_visit h.keys (x := "perm_z_walk") (by kernel_rfl) h.permZ _
  · exact lookClosed h
  · exact squeezeClosed h h.trashChallenge
  · apply Closing.optional
    exact close_visit h.keys (x := "trashcan_walk") (by kernel_rfl) h.trashcan _
  · exact squeezeClosed h h.y

theorem secondClosed : Closing cs z.secondRaw z.second := by
  exact ((close_visit h.keys (x := "quotient_walk") (by kernel_rfl) h.quotientLimb z.s.quotient).append
    (squeezeClosed h h.x) h.keys).append (fieldClosed h _) h.keys

theorem lastClosed : Closing cs z.lastRaw z.last := by
  have first := ((squeezeClosed h h.x1).append (squeezeClosed h h.x2) h.keys).append
    (copyClosed h h.fCom) h.keys
  rw [Site.last,List.append_assoc _ (cutAt ..)]
  exact (first.append (cutClosed h _) h.keys).append (copyClosed h h.pi) h.keys

theorem closed : Closing cs z.raw (z.code mismatch) := by
  rw [z.raw_eq]
  exact (headClosed h).append
    ((h.beginClosed.append (h.secondClosed.append h.lastClosed h.keys) h.keys).append
      (endClosed h) h.keys) h.keys

theorem slice {pv : PlanView} {m : Model} (ht : Taken z pv) (hm : constTableOf m = cs) :
    sliceOf pv m .transcriptParser = z.code mismatch := by
  change inlineContractConstants (constTableOf m) (emitTranscriptParser pv) = _
  rw [hm,ht.raw_eq,h.closed.result]

end Hits

#assert_axioms Hits.slice [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
