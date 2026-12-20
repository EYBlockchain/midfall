import Midfall.Compiler.Transcript.Memory

/-! Pointwise framing for all writes in an arbitrary translated suffix.
This also preserves the entire VK payload across the parser. -/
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


variable {e : Effect} {xs : List Effect} {i : Nat} {a : Row G}

theorem Away.not_here (h : Away q n p m) (hi : i < n) : ¬(p ≤ q+i ∧ q+i < p+m) := by
  unfold Away at h
  omega

theorem Effect.spares.byte (h : e.spares q n) (hi : i < n) :
    write cd mem e (q+i) = mem (q+i) := by
  cases e with
  | check _ => rfl
  | store d v => exact ite_eq_right (Away.not_here h hi)
  | point d p | copy d p => exact ite_eq_right (Away.not_here h hi)
  | squeeze t len d =>
    obtain ⟨ht,hd⟩ := h
    rw [write,roll,storeWord,ite_eq_right (hd.not_here hi),storeWord,ite_eq_right (ht.not_here hi)]

theorem Spared.byte (h : Spared q n xs) (hi : i < n) :
    applyAll cd mem xs (q+i) = mem (q+i) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp h
    exact (ih (mem := write cd mem e) hb).trans (Effect.spares.byte ha hi)

theorem Spared.bytes (h : Spared q n xs) :
    Parser.bytes (applyAll cd mem xs) q n = Parser.bytes mem q n := by
  unfold Parser.bytes readBytes
  congr 2
  exact VkWindow.map_congr_of _ _ _ fun i hi => h.byte (List.mem_range.mp hi)

theorem Spared.load (h : Spared q 32 xs) :
    loadWord (applyAll cd mem xs) q = loadWord mem q :=
  Midfall.Yul.Word.loadWord_congr _ _ _ fun _ hi => h.byte hi

theorem Row.retain (h : a.Holds codec cd mem) (hs : a.slot.Safe tm p n xs) :
    a.Holds codec cd (applyAll cd mem xs) := by
  cases a <;> simp only [Row.Holds,Row.slot,Slot.Safe] at h hs ⊢
  · exact hs.2.bytes.trans h
  · exact hs.2.load.trans h
  · exact h
  · exact hs.2.load.trans h
  · obtain ⟨_,_,_,_,hd,hp⟩ := hs
    exact ⟨hd.load.trans h.1,hp.load.trans h.2⟩

#assert_axioms Spared.byte [propext, Classical.choice, Quot.sound] native []
#assert_axioms Spared.bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Spared.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Row.retain [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
