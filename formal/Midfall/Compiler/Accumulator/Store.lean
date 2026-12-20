import Midfall.Compiler.Accumulator.Point
import Midfall.Compiler.Transcript.Memory

/-! All four output words are written before the point enters the
precompile scratch buffer. No assumptions about fresh memory are
needed. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

variable {c : ExternalCalls} {gas : ExternalGas}
  {f : FunEnv (Dialect c gas)} {V W : VEnv (Dialect c gas)}
  {s t : EvmState} {l : Vm.Plan} {offset : Nat}

open Opening (store Outside)

variable {dst n : Nat} {x y : Expr} {a b : U256}

def put (s : EvmState) (dst : Nat) (q : Point) : EvmState :=
  store (store (store (store s dst q.xh) (dst+32) q.xl) (dst+64) q.yh) (dst+96) q.yl

theorem put_bytes (s : EvmState) (dst : Nat) (q : Point) :
    bytesAt (put s dst q) dst 128 = q.bytes := by
  change Parser.bytes (put s dst q).memory dst 128 = _
  simp only [put,store]
  rw [Parser.append_word _ dst 96,Parser.append_word _ dst 64,Parser.append_word _ dst 32,
    Parser.store_word]
  rfl

theorem put_frame (s : EvmState) (dst : Nat) (q : Point) : Opening.Frame s (put s dst q) :=
  ⟨Yul.Bridge.WorldEq.refl s,rfl,rfl⟩

theorem put_outside (s : EvmState) (dst : Nat) (q : Point) :
    Outside s (put s dst q) dst 128 := by
  intro i hi
  simp only [put,store,storeWord]
  split_ifs <;> first | rfl | omega

theorem word_nat {p : Nat} (h : p < 2^256) : (word p).toNat = p := Nat.mod_eq_of_lt h

theorem word_sum (p n : Nat) : word p + word n = word (p+n) :=
  (BitVec.ofNat_add _ _).symm

theorem Val.add_lit (n : Nat) (h : Value f V s x (word dst)) :
    Value f V s (yop .add [x,ylit n]) (word (dst+n)) := by
  rw [← word_sum]
  exact Val.add h (Val.literal n)

theorem Val.store {rest : Body} (hx : Value f V s x (word dst))
    (hy : Value f V s y a) (hd : dst < 2^256)
    (k : ExecStmts (Dialect c gas) f V (Opening.store s dst a) rest W t .normal) :
    ExecStmts (Dialect c gas) f V s (yexpr (yop .mstore [x,y]) :: rest) W t .normal := by
  refine Step.seqCons (Step.exprStmt (Step.builtinOk
    (Step.argsCons (Step.argsCons Step.argsNil hy) hx) ?_)) k
  have run : (Dialect c gas).Builtin .mstore [word dst,a] s
      (.ok [] (Opening.store s (word dst).toNat a)) := rfl
  rwa [word_nat hd] at run

def stores (xh xl yh yl : Expr) : Body :=
  [ yexpr (yop .mstore [yvar "dst",xh])
  , yexpr (yop .mstore [yop .add [yvar "dst",ylit 32],xl])
  , yexpr (yop .mstore [yop .add [yvar "dst",ylit 64],yh])
  , yexpr (yop .mstore [yop .add [yvar "dst",ylit 96],yl]) ]

open Val (localVar literal)

theorem zeros (hd : dst+128 ≤ 2^256) (h : V.get "dst" = some (word dst)) :
    ExecStmts (Dialect c gas) f V s (stores (ylit 0) (ylit 0) (ylit 0) (ylit 0))
      V (put s dst origin) .normal := by
  refine Val.store (localVar "dst" (word dst) h) (literal 0) (by omega) ?_
  refine Val.store (Val.add_lit 32 (localVar "dst" (word dst) h)) (literal 0) (by omega) ?_
  refine Val.store (Val.add_lit 64 (localVar "dst" (word dst) h)) (literal 0) (by omega) ?_
  exact Val.store (Val.add_lit 96 (localVar "dst" (word dst) h)) (literal 0)
    (by omega) Step.seqNil

theorem affine {q : Point} (hd : dst+128 ≤ 2^256) (h : V.get "dst" = some (word dst))
    (hx : V.get "x_hi" = some q.xh) (hx' : V.get "x_lo" = some q.xl)
    (hy : V.get "y_hi" = some q.yh) (hy' : V.get "y_lo" = some q.yl) :
    ExecStmts (Dialect c gas) f V s (stores (yvar "x_hi") (yvar "x_lo")
      (yvar "y_hi") (yvar "y_lo")) V (put s dst q) .normal := by
  refine Val.store (localVar "dst" (word dst) h) (localVar "x_hi" q.xh hx) (by omega) ?_
  refine Val.store (Val.add_lit 32 (localVar "dst" (word dst) h))
    (localVar "x_lo" q.xl hx') (by omega) ?_
  refine Val.store (Val.add_lit 64 (localVar "dst" (word dst) h))
    (localVar "y_hi" q.yh hy) (by omega) ?_
  exact Val.store (Val.add_lit 96 (localVar "dst" (word dst) h))
    (localVar "y_lo" q.yl hy') (by omega) Step.seqNil

#assert_axioms put_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms put_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms put_outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Val.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms zeros [propext, Classical.choice, Quot.sound] native []
#assert_axioms affine [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

