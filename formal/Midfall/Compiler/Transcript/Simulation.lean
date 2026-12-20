import Midfall.Compiler.Transcript.Buffer

/-! Lockstep simulation of a native transcript with the required parser
effects. No distributional premise or exclusion of degenerate challenges. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

open Midfall.Generator.PlanNew (pn)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {t u v : Transcript}
  {p q tm n dst : Nat} {mem : Ram}

open Midfall.LoweringV3.ModexpGeneral (readBytes_append readBytes_storeWord_disjoint)
open Midfall.LoweringV3.VkWindow (readBytes_copyInto_window readBytes_copyInto_disjoint)
open Midfall.LoweringV3.PcsRows (readBytes_storeWord_32)
open Midfall.Yul.Word (loadWord_storeWord_same loadWord_storeWord_disjoint)
variable {w : U256} {m : Nat} {b : Bytes}


variable {a : Row G} {es : List (Event G)} {tail : List Effect}

theorem advance (h : Buffer tm n mem t)
    (hf : Flow codec t (a.event :: es) u) (hl : Laid codec cd p (a.event :: es) q)
    (hs : a.slot.Safe tm p n tail) :
    let m := applyAll cd mem (a.slot.effects tm p n)
    ∃ t', Flow codec t' es u ∧ Laid codec cd (a.slot.advance p) es q ∧
      Buffer tm (a.slot.nextSize n) m t' ∧ a.Holds codec cd m := by
  cases a <;> simp only [Row.event,Row.Holds,Row.slot,Slot.Safe,Slot.effects,Slot.advance,
    Slot.nextSize,applyAll,List.foldl_cons,List.foldl_nil,write,Val.value,Atom.value] at hf hl hs ⊢
  · cases hf with
    | point read flow =>
      cases hl with
      | point raw next =>
        exact ⟨_,flow,next,(h.point read raw).copy hs.1 p 128 cd,copy_bytes _ _ raw⟩
  · cases hf with
    | scalar read flow =>
      cases hl with
      | scalar raw next =>
        refine ⟨_,flow,next,(h.store (by have := hs.1; omega) _).scalar read raw,?_⟩
        rw [loadWord_storeWord_disjoint _ _ _ _ (.inr (by have := hs.1; omega)),
          loadWord_storeWord_same,raw]
  · cases hf with
    | scalar read flow =>
      cases hl with
      | scalar raw next =>
        subst p
        exact ⟨_,flow,next,h.scalar read raw,raw⟩
  · cases hf with
    | squeeze read flow =>
      cases hl with
      | squeeze next => exact ⟨_,flow,next,h.squeeze read hs.1⟩
  · cases hf with
    | squeeze read flow =>
      cases hl with
      | squeeze next =>
        obtain ⟨rfl,hd,hq,ha,_⟩ := hs
        exact ⟨_,flow,next,h.cut read hd hq ha p⟩

theorem simulation {rs : List (Row G)} (h : Buffer tm n mem t)
    (hf : Flow codec t (rs.map Row.event) u)
    (hl : Laid codec cd p (rs.map Row.event) q)
    (hs : safe tm p n (rs.map Row.slot) = true) :
    Saved codec cd (applyAll cd mem (script tm p n (rs.map Row.slot))) rs := by
  induction rs generalizing t mem n p with
  | nil => simp [Saved]
  | cons a rs ih =>
    rw [List.map_cons] at hf hl hs
    obtain ⟨ha,hr⟩ := safe_cons hs
    obtain ⟨t',hf',hl',hb,hm⟩ := advance h hf hl ha
    rw [List.map_cons,script,apply_append,saved_cons]
    exact ⟨Row.retain hm ha,ih hb hf' hl' hr⟩

#assert_axioms advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms simulation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
