import Midfall.Compiler.Coverage.SyntaxTraceCoordinates

/-! The point helper fails safely or copies exactly 128 bytes and increments the buffer cursor. -/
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


theorem point_body (ff : Fails key fs) (hl : boundary ≤ buf.toNat) (hu : buf.toNat+128 ≤ 2^256) :
    Runs key boundary fs (pointVars buf src 0) h Parser.pointBody
      (Exact (highs ++ pointVars buf src (buf+128)) (forget h buf.toNat 128)) 96 := by
  apply Exec.thenExact (Exec.introOne (calldata
    (Atom.var (x := "cptr") (v := .number src) rfl (by decide)) (by decide)))
  apply Exec.thenExact (Exec.introOne (coordinate (src := src) rfl 32 (by decide)))
  apply Exec.thenExact (Exec.introOne (coordinate (src := src) rfl 64 (by decide)))
  apply Exec.thenExact (Exec.introOne (coordinate (src := src) rfl 96 (by decide)))
  apply Exec.thenExact (ff.cond _ (high_zero (x := "x_hi_word") rfl (by decide)) (by decide))
  apply Exec.thenExact (ff.cond _ (high_zero (x := "y_hi_word") rfl (by decide)) (by decide))
  apply Exec.thenExact (Exec.introOne (high_bits (x := "x_hi_word") rfl (by decide)))
  apply Exec.thenExact (Exec.introOne (high_bits (x := "y_hi_word") rfl (by decide)))
  apply Exec.thenExact (ff.cond _ (canonical (x := "x_hi") (y := "x_lo") rfl rfl (by decide))
    (by decide))
  apply Exec.thenExact (ff.cond _ (canonical (x := "y_hi") (y := "y_lo") rfl rfl (by decide))
    (by decide))
  have hc : Exec key boundary fs (highs ++ pointVars buf src 0) h
      (.exprStmt (.builtin .calldatacopy [.var "buf_len",.var "cptr",num 128]))
      (Exact (highs ++ pointVars buf src 0) (forget h buf.toNat 128)) 85 :=
    Exec.effect (Eval.callData (n := 2) (.var (v := .number buf) rfl (by decide))
      (.var (v := .number src) rfl (by decide)) (.num _ (by decide)) (by decide)
      (.inr (.inr ⟨hl,hu⟩)) (by decide)) (fun _ _ hh => ⟨rfl,hh.2⟩)
  apply Exec.thenExact hc
  exact (Exec.setOne (Atom.binary (n := 2) (.var (v := .number buf) rfl (by decide))
    (.num 128 (by decide)) (by decide) rfl (by decide))).one (by decide)

theorem Book.point_run (hb : Book key fs parent) (hs : Saved cell h) (hd : 128 ≤ d)
    (hl : boundary ≤ buf.toNat) (hu : buf.toNat+128 ≤ 2^256) (ha : Away cell buf.toNat 128) :
    Finishes (applyFun (engine key boundary d) fs "common_uncompressed_g1" [.number buf,.number src] h)
      (Ret cell (.lit (buf+128))) := by
  have he : Exec key boundary parent (pointVars buf src 0) h (.block Parser.pointBody)
      (Exact (pointVars buf src (buf+128)) (forget h buf.toNat 128)) 97 :=
    Exec.exactBlock (point_body (src := src) hb.stops.push hl hu)
  apply hb.point.run he _ (by omega)
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨⟨_,rfl,rfl⟩,hs.forget ha⟩

#assert_axioms point_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.point_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
