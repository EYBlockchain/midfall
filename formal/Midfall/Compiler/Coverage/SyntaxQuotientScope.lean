import Midfall.Compiler.Coverage.SyntaxCallerScope
import Midfall.Compiler.Coverage.SyntaxQvmParsed

/-! The inline bytecode interpreter sees the modulus and its own failure helper. Other names are private. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}

open GenAst
variable {extra : Prototypes} {p : Decider.Shell.Pin} {c : Bool}
  {prog : QuotientProgram} {r : Qvm.Replies} {ctx : PartialCtx}

theorem qvm_optional : Optional Qvm.signatures := by unfold Optional; decide +kernel

theorem qvm_bridge (hh : Supply common cs) (p : Decider.Shell.Pin) (c : Bool)
    (hx : xs ⊆ walked) :
    Bridge Qvm.names Qvm.root (frame cs p c Qvm.signatures (xs ++ active)) := by
  have hm := bridge_main hh p c qvm_optional hx
  refine ⟨hh.sub Qvm.names_common,hm.locals,
    fun _ hv => hm.vars ((show Qvm.root.vars ⊆ main.vars by decide +kernel) hv),?_,?_,rfl,rfl,rfl⟩
  · exact fun x hxt hu => (show main.used ⊆ Qvm.root.used by decide +kernel) (hm.used x hxt hu)
  · intro f k hv
    change [("q_program_fail",(0,0))].lookup f = some k at hv
    simp only [List.lookup_cons] at hv
    split at hv
    · rename_i eq
      simp only [beq_iff_eq] at eq
      subst f
      cases hv
      cases c <;> rfl
    · cases hv

theorem qvm_ok (hh : Supply common cs) (p : Decider.Shell.Pin) (c : Bool)
    (hx : xs ⊆ walked) (h : Qvm.Certificate ctx prog r) :
    Chunk (frame cs p c Qvm.signatures (xs ++ active)) (Solidity.vmNumerator ctx) :=
  Chunk.of_seq (qvm_bridge hh p c hx) (Qvm.program_ok h.active h.bounds h.valid h.pow)

theorem linear_shape (hn : n < 2^256) :
    shape 64 (emitQuotientLinAt n) = shape 64 (emitQuotientLinAt 0) := by
  simp only [emitQuotientLinAt,yblock,ylet,ylit,shape_cons,shape_nil,shapeStmt,reduced,
    Option.map_some,lit_num hn]
  all_goals rfl

theorem linear_typed (hn : n < 2^256) :
    seq 63 common main (emitQuotientLinAt n) = true :=
  seq_of_shape (linear_shape hn) (by decide +kernel)

theorem linear_ok (hh : Supply common cs) (p : Decider.Shell.Pin) (c : Bool)
    (he : Optional extra) (hx : xs ⊆ walked) (hn : n < 2^256) :
    Chunk (frame cs p c extra (xs ++ active)) (emitQuotientLinAt n) :=
  typed_main hh p c he hx (linear_typed hn)

#assert_axioms qvm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
