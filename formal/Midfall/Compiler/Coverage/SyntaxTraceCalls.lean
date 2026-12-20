import Midfall.Compiler.Coverage.SyntaxTraceLegal
import Midfall.Compiler.Coverage.SyntaxTraceExpression
import Midfall.Compiler.Coverage.SyntaxTraceLocals

/-! Resolve the transcript helpers and transfer the initialization and common-word calls. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Midfall.Assumptions (r)
open Midfall.LoweringV3.TranscriptRows
open Vm.Execution (Code)
variable {σ τ ρ : Parser.Vars} {atom atom' : Parser.Atom} {value : Parser.Val}
  {tm fuel : Nat} {cell : Cell} {env : Funs} {code : Code}
  {res : Parser.Result} {events : List Parser.Effect} {es : List E}

variable {buf src dst : U256} {parent : Funs}


structure Book (key : Option (List UInt8)) (fs parent : Funs) : Prop where
  fail : Fails key fs
  stops : Fails key parent
  init : Resolves fs "transcript_init" ⟨[],["buf_len"],transcriptInitBody boundary⟩ parent
  common : Resolves fs "common_word" ⟨["buf_len","word"],["ret"],commonWordBody⟩ parent
  point : Resolves fs "common_uncompressed_g1"
    ⟨["buf_len","cptr"],["ret"],Parser.pointBody⟩ parent
  squeeze : Resolves fs "squeeze_to" ⟨["buf_len","mptr"],["ret"],squeezeToBody boundary r⟩ parent

theorem Book.push (hb : Book key fs parent) : Book key ([]::fs) parent :=
  ⟨hb.fail.push,hb.stops,hb.init.push,hb.common.push,hb.point.push,hb.squeeze.push⟩

theorem Book.of_check (hp : Decider.Routine.parserCheck boundary b = true) :
    Book key [YulSemantics.hoist evm b] [YulSemantics.hoist evm b] := by
  have hf := fails (key := key) hp
  simp only [Decider.Routine.parserCheck,Bool.and_eq_true] at hp
  exact ⟨hf,hf,Resolves.checked hp.1.1.1.2,Resolves.checked hp.1.1.2,
    Resolves.checked hp.1.2,Resolves.checked hp.2⟩

def Ret (cell : Cell) (a : Parser.Atom) (vs : Values) (k : Heap) : Prop :=
  (∃ v, vs = [v] ∧ Fits a v) ∧ Saved cell k

theorem Book.init_run (hb : Book key fs parent) (hs : Saved cell h) (hd : 128 ≤ d) :
    Finishes (applyFun (engine key boundary d) fs "transcript_init" [] h)
      (Ret cell (.lit (word boundary))) := by
  have hr : Exec key boundary parent [("buf_len",.number 0)] h
      (.block (transcriptInitBody boundary)) (Exact [("buf_len",.number (word boundary))] h) 8 :=
    Exec.exactBlock ((Exec.setOne (Atom.num boundary (n := 5) (by decide))).one (by decide))
  apply hb.init.run hr _ (by omega)
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨⟨_,rfl,rfl⟩,hs⟩

theorem Book.common_run (hb : Book key fs parent) (hs : Saved cell h) (hd : 128 ≤ d)
    (hl : boundary ≤ buf.toNat) (hu : buf.toNat+32 ≤ 2^256) (ha : Away cell buf.toNat 32) :
    Finishes (applyFun (engine key boundary d) fs "common_word" [.number buf,v] h)
      (Ret cell (.lit (buf+32))) := by
  let ys : Vars := [("buf_len",.number buf),("word",v),("ret",.number 0)]
  have he : Exec key boundary parent ys h (.block commonWordBody)
      (Exact (Permissions.set ys "ret" (.number (buf+32))) (Permissions.store h buf.toNat v)) 24 := by
    apply Exec.block (after := Exact (Permissions.set ys "ret" (.number (buf+32)))
      (Permissions.store h buf.toNat v))
    · have h₁ : Exec key boundary ([]::parent) ys h
          (.exprStmt (.builtin .mstore [.var "buf_len",.var "word"]))
          (Exact ys (Permissions.store h buf.toNat v)) 22 :=
        Exec.effect (Eval.store (n := 2) (.var (v := .number buf) rfl (by decide))
          (.var (v := v) rfl (by decide)) (by decide) (.inr (.inr ⟨hl,hu⟩)) (by decide))
          (fun _ _ hh => ⟨rfl,hh.2⟩)
      apply Exec.thenExact h₁
      exact (Exec.setOne (Atom.binary (n := 2) (.var (v := .number buf) rfl (by decide))
        (.num 32 (by decide)) (by decide) rfl (by decide))).one (by decide)
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  apply hb.common.run he _ (by omega)
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨⟨_,rfl,rfl⟩,hs.store ha _⟩

#assert_axioms Book.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.of_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.init_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.common_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
