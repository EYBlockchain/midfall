import Midfall.Compiler.Accumulator.MsmRun

/-! One scratch record consists of the complete point followed by
its unreduced scalar word. Its byte-level specification holds whether
or not the final conditional call is enabled. -/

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

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {codec : G1Codec G} {c₂ : G2Enc G₂} {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {s t u : EvmState} {dst sp : Nat} {q : Point} {w : U256}

open Opening (store copy copy_read Outside)
variable {z : Mark} {n p : Nat}

def staged (s : EvmState) (dst sp : Nat) (w : U256) :=
  store (copy s sp dst) (sp+128) w

def prepared (s : EvmState) (dst sp : Nat) (q : Point) (w : U256) :=
  staged (put s dst q) dst sp w

theorem prepared_bytes (s : EvmState) (dst sp : Nat) (q : Point) (w : U256) :
    bytesAt (prepared s dst sp q w) sp 160 = q.bytes ++ wordToBytesBE w := by
  change Parser.bytes (storeWord (copy (put s dst q) sp dst).memory (sp+128) w) sp 160 = _
  rw [Parser.append_word _ sp 128]
  change bytesAt (copy (put s dst q) sp dst) sp 128 ++ wordToBytesBE w = _
  rw [copy_read,put_bytes]

theorem staged_outside (s : EvmState) (dst sp : Nat) (w : U256) :
    Outside s (staged s dst sp w) sp 160 := by
  intro i hi
  simp only [staged,copy,store,copyWithin,storeWord]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem prepared_frame (s : EvmState) (dst sp : Nat) (q : Point) (w : U256) :
    Opening.Frame s (prepared s dst sp q w) :=
  ⟨Yul.Bridge.WorldEq.refl s,rfl,rfl⟩

structure Side (codec : G1Codec G) (z : Mark) (q : Point) (w : U256) (dst sp : Nat)
    (s t : EvmState) : Prop extends Opening.Frame s t where
  outside : ∀ i, (i < dst ∨ dst+128 ≤ i) → (i < sp ∨ sp+160 ≤ i) → t.memory i = s.memory i
  output : z.ok = true → ∀ Q, carried codec q w = some Q →
    bytesAt t dst 128 = codec.toEip (gsmul (scalar w) Q)

theorem Side.of_loaded (h : Loaded codec z q w dst (prepared s dst sp q w) t) :
    Side codec z q w dst sp s t := by
  refine ⟨(prepared_frame ..).trans h.toFrame,?_,h.output⟩
  intro i hd hs
  exact (h.outside i hd).trans ((staged_outside (put s dst q) dst sp w i hs).trans
    (put_outside s dst q i hd))

theorem Side.keep (h : Side codec z q w dst sp s t) (hd : p+n ≤ dst ∨ dst+128 ≤ p)
    (hs : p+n ≤ sp ∨ sp+160 ≤ p) : bytesAt t p n = bytesAt s p n := by
  unfold bytesAt readBytes
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact h.outside (p+i) (by omega) (by omega)

theorem Val.copy {c : ExternalCalls} {f : FunEnv (Dialect c gas)}
    {V W : VEnv (Dialect c gas)} {x y : Expr} {rest : Body}
    (hx : Value f V s x (word sp)) (hy : Value f V s y (word dst))
    (hs : sp < 2^256) (hd : dst < 2^256)
    (k : ExecStmts (Dialect c gas) f V (Opening.copy s sp dst) rest W t .normal) :
    ExecStmts (Dialect c gas) f V s (yexpr (yop .mcopy [x,y,ylit 128]) :: rest) W t .normal := by
  refine Step.seqCons (Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons
    (Step.argsCons Step.argsNil (Val.literal 128)) hy) hx) ?_)) k
  have run : (Dialect c gas).Builtin .mcopy [word sp,word dst,word 128] s
      (.ok [] (Opening.copy s (word sp).toNat (word dst).toNat)) := rfl
  rwa [word_nat hs,word_nat hd] at run

#assert_axioms prepared_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Side.of_loaded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Side.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Val.copy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

