import Midfall.Compiler.Transcript.Coordinate

/-! Total execution of point absorption after the preflight check, including
the four precise word loads, padding, masks, and coordinate comparisons. -/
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

open YulSemantics (hoist)
open PointCheck (copied)
variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}

theorem cd_first (env : Env cd s) (hp : VEnv.get V "cptr" = some ptr) :
    EvalExpr (Dialect c gas) funs V s (.builtin .calldataload [.var "cptr"])
      (.vals [cdWord cd ptr.toNat] s) := by
  rw [← wordFrom_cdWord,← env.calldata]
  exact Step.builtinOk (Step.argsCons Step.argsNil (Step.var hp)) rfl

theorem cd_next (env : Env cd s) (hp : VEnv.get V "cptr" = some ptr)
    (k : Nat) (h : ptr.toNat + k < 2^256) :
    EvalExpr (Dialect c gas) funs V s
      (.builtin .calldataload [.builtin .add [.var "cptr",num k]])
      (.vals [cdWord cd (ptr.toNat+k)] s) := by
  have a : EvalExpr (Dialect c gas) funs V s (.builtin .add [.var "cptr",num k])
      (.vals [ptr + word k] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ k))
      (Step.var hp)) rfl
  rw [← wordFrom_cdWord,← env.calldata,← toNat_add_ofNat ptr k h]
  exact Step.builtinOk (Step.argsCons Step.argsNil a) rfl

theorem copy_ok (env : Env cd s) (dst p : Nat) :
    Same s (PointCheck.copied s dst p) (copyInto s.memory dst p 128 cd.data.toList) := by
  unfold Same PointCheck.copied
  rw [env.calldata]
  rfl

theorem copy_run (hb : VEnv.get V "buf_len" = some buf) (hp : VEnv.get V "cptr" = some ptr) :
    ExecStmt (Dialect c gas) funs V s
      (.exprStmt (.builtin .calldatacopy [.var "buf_len",.var "cptr",num 128])) V
      (PointCheck.copied s buf.toNat ptr.toNat) .normal := by
  refine Step.exprStmt (Step.builtinOk (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 128)) (Step.var hp))
    (Step.var hb)) ?_)
  rfl

set_option maxHeartbeats 1000000 in
theorem point_body (funs : FunEnv (Dialect c gas)) (env : Env cd s) (buf ptr : U256)
    (h : ptr.toNat + 96 < 2^256) (hw : g1WordsOk cd ptr.toNat = true) :
    ExecStmt (Dialect c gas) funs [("buf_len",buf),("cptr",ptr),("ret",0)] s
      (.block pointBody) [("buf_len",buf),("cptr",ptr),("ret",buf+128)]
      (PointCheck.copied s buf.toNat ptr.toNat) .normal := by
  simp only [g1WordsOk,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hx,hy⟩,hxc⟩,hyc⟩ := hw
  let fs := hoist (Dialect c gas) pointBody :: funs
  let W : VEnv (Dialect c gas) := [("buf_len",buf),("cptr",ptr),("ret",0)]
  let A := ("x_hi_word",cdWord cd ptr.toNat) :: W
  let B := ("x_lo",cdWord cd (ptr.toNat+32)) :: A
  let C := ("y_hi_word",cdWord cd (ptr.toNat+64)) :: B
  let D := ("y_lo",cdWord cd (ptr.toNat+96)) :: C
  let X := ("x_hi",cdWord cd ptr.toNat) :: D
  let Y := ("y_hi",cdWord cd (ptr.toNat+64)) :: X
  let z := PointCheck.copied s buf.toNat ptr.toNat
  have ha := cd_first (funs := fs) (V := W) (ptr := ptr) env rfl
  have hb := cd_next (funs := fs) (V := A) (ptr := ptr) env rfl 32 (by omega)
  have hc := cd_next (funs := fs) (V := B) (ptr := ptr) env rfl 64 (by omega)
  have hd := cd_next (funs := fs) (V := C) (ptr := ptr) env rfl 96 h
  have sx := shift_run (funs := fs) (V := D) (s := s) (x := "x_hi_word") rfl hx
  have sy := shift_run (funs := fs) (V := D) (s := s) (x := "y_hi_word") rfl hy
  have mx := mask_run (funs := fs) (V := D) (s := s) (x := "x_hi_word") rfl hx
  have my := mask_run (funs := fs) (V := X) (s := s) (x := "y_hi_word") rfl hy
  have gx := coordinate_run (funs := fs) (V := Y) (s := s) (upper := "x_hi")
    (lower := "x_lo") rfl rfl hxc
  have gy := coordinate_run (funs := fs) (V := Y) (s := s) (upper := "y_hi")
    (lower := "y_lo") rfl rfl hyc
  have cp := copy_run (funs := fs) (V := Y) (s := s) (buf := buf) (ptr := ptr) rfl rfl
  have vb : EvalExpr (Dialect c gas) fs Y z (.var "buf_len") (.vals [buf] z) := Step.var rfl
  have ret : EvalExpr (Dialect c gas) fs Y z (.builtin .add [.var "buf_len",num 128])
      (.vals [buf+128] z) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 128)) vb) rfl
  exact Step.block (Step.seqCons (Step.letVal (vars := ["x_hi_word"]) ha rfl)
    (Step.seqCons (Step.letVal (vars := ["x_lo"]) hb rfl)
    (Step.seqCons (Step.letVal (vars := ["y_hi_word"]) hc rfl)
    (Step.seqCons (Step.letVal (vars := ["y_lo"]) hd rfl)
    (Step.seqCons sx (Step.seqCons sy (Step.seqCons (Step.letVal (vars := ["x_hi"]) mx rfl)
    (Step.seqCons (Step.letVal (vars := ["y_hi"]) my rfl)
    (Step.seqCons gx (Step.seqCons gy (Step.seqCons cp
    (Step.seqCons (Step.assignVal (vars := ["ret"]) ret rfl) Step.seqNil))))))))))))

theorem point_call (hf : Routines tm funs) (env : Env cd t)
    (ha : EvalArgs (Dialect c gas) funs V s es (.vals [buf,ptr] t))
    (h : ptr.toNat + 96 < 2^256) (hw : g1WordsOk cd ptr.toNat = true) :
    EvalExpr (Dialect c gas) funs V s (.call "common_uncompressed_g1" es)
      (.vals [buf+128] (PointCheck.copied t buf.toNat ptr.toNat)) := by
  obtain ⟨inner,hi⟩ := hf.point
  exact Step.callOk ha hi rfl (point_body inner env buf ptr h hw) (.inl rfl)

#assert_axioms cd_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_call [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
