import Midfall.Compiler.Accumulator.Msm

/-! The actual staticcall, exact return-size test and failure marker.
A disabled branch leaves all memory unchanged. In particular an
earlier failed call remains marked after a later disabled branch. -/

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

open Val (localVar literal)
open Midfall.LoweringV3.PcsRows (venv_set_length venv_set_eq_self)
open Midfall.LoweringV2.Blocks.VkLoading (vk_get_set_of_some)

structure Mark where
  ok : Bool
  failed : Bool

def initial : Mark := ⟨true,false⟩
def enabled (z : Mark) (q : Point) (w : U256) := (z.ok && q.ok) && canonical w
def tested (ok : Bool) : Mark := ⟨ok,!ok⟩

def result (codec : G1Codec G) (z : Mark) (q : Point) (w : U256) :=
  if enabled z q w then tested (codec.ofEip? q.bytes).isSome else ⟨false,z.failed⟩

def writeResult {c : ExternalCalls} (V : VEnv (Dialect c gas)) (z : Mark) :=
  (V.set "out" (b2w z.ok)).set "precompile_failed" (b2w z.failed)

def invoke (len : Expr) (dst : Nat) :=
  yif (yvar "out") (msm (ylit 12000) len (ylit dst))

variable {ok : Bool} {len : Expr} {z : Mark}

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem result_ok (codec : G1Codec G) (z : Mark) (q : Point) (w : U256) :
    (result codec z q w).ok = (z.ok && (carried codec q w).isSome) := by
  unfold result
  split
  · rename_i h
    simp only [enabled,Bool.and_eq_true] at h
    rw [carried,h.1.1,h.1.2,h.2]
    rfl
  · rename_i h
    by_cases hz : z.ok = true
    · rw [enabled,hz,Bool.true_and] at h
      rw [hz,carried,ite_eq_right h]
      rfl
    rw [Bool.eq_false_iff.mpr hz]
    rfl

theorem response_bit (ok : Bool) {n : Nat} (h : ok = true → n = 128) :
    b2w ok &&& b2w (word n = word 128) = b2w ok := by
  cases ok
  · change (0#256 &&& _) = 0#256
    rw [BitVec.zero_and]
  · rw [h rfl,decide_eq_true rfl]
    rfl

theorem issue_exec (h : Issued product gas sp dst s t ok)
    (hs : V.get "acc_scratch" = some (word sp))
    (hn : Value f V s len 160) :
    EvalExpr (Dialect (callsOf product) gas) f V s
      (yop .staticcall [ylit 12000,ylit 12,yvar "acc_scratch",len,ylit dst,ylit 128])
      (.vals [b2w ok] t) :=
  Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (literal 128)) (literal dst)) hn)
    (localVar "acc_scratch" (word sp) hs)) (literal 12)) (literal 12000)) h

theorem response_eval (hn : ok = true → t.returndata.length = 128)
    (ho : V.get "out" = some (b2w ok)) :
    Value f V t (yop .and [yvar "out",yop .eq [yop .returndatasize [],ylit 128]]) (b2w ok) := by
  have size : Value f V t (yop .returndatasize []) (word t.returndata.length) :=
    Step.builtinOk Step.argsNil rfl
  have read := Val.and (localVar "out" (b2w ok) ho) (Val.eq size (literal 128))
  rw [response_bit ok hn] at read
  exact read

theorem issued_run (h : Issued product gas sp dst s t ok) (hr : ok = true → t.returndata.length = 128)
    (hs : V.get "acc_scratch" = some (word sp)) (ho : V.get "out" = some 1)
    (hn : Value f V s len 160) :
    ExecStmts (Dialect (callsOf product) gas) f V s (msm (ylit 12000) len (ylit dst))
      (writeResult V (tested ok)) t .normal := by
  have ho' : (V.set "out" (b2w ok)).get "out" = some (b2w ok) := vk_get_set_of_some ho
  refine Step.seqCons (V1 := V.set "out" (b2w ok)) (st1 := t)
    (Step.assignVal (issue_exec h hs hn) rfl) ?_
  refine Val.assign (response_eval hr ho') ?_
  rw [venv_set_eq_self ho']
  refine Val.assign (Val.isZero (localVar "out" (b2w ok) ho')) ?_
  rw [zero_word]
  exact Step.seqNil

theorem invoke_run (h : Issued product gas sp dst s t ok) (hr : ok = true → t.returndata.length = 128)
    (hs : V.get "acc_scratch" = some (word sp)) (ho : V.get "out" = some 1)
    (hn : ∀ f : FunEnv (Dialect (callsOf product) gas), Value f V s len 160) :
    ExecStmt (Dialect (callsOf product) gas) f V s (invoke len dst)
      (writeResult V (tested ok)) t .normal := by
  refine Step.ifTrue (localVar "out" 1 ho) (show (1 : U256) ≠ 0 by decide)
    (Sequence.scope (issued_run h hr hs ho (hn _)) ?_)
  have len' : (writeResult V (tested ok)).length = V.length := by
    rw [writeResult,venv_set_length (D := Dialect (callsOf product) gas),
      venv_set_length (D := Dialect (callsOf product) gas)]
  rw [YulSemantics.restore,len',Nat.sub_self,List.drop_zero]

structure Loaded (codec : G1Codec G) (z : Mark) (q : Point) (w : U256) (dst : Nat)
    (s t : EvmState) : Prop extends Opening.Frame s t where
  outside : Opening.Outside s t dst 128
  output : z.ok = true → ∀ Q, carried codec q w = some Q →
    bytesAt t dst 128 = codec.toEip (gsmul (scalar w) Q)

theorem invoke_total (hc : G1CodecLaws codec) (he : Eip2537.Holds (P := P) codec c₂ product)
    (hs : sp < 2^256) (hd : dst < 2^256)
    (hm : bytesAt s sp 160 = q.bytes ++ wordToBytesBE w)
    (hp : V.get "acc_scratch" = some (word sp)) (ho : V.get "out" = some (b2w (enabled z q w)))
    (hf : V.get "precompile_failed" = some (b2w z.failed))
    (hn : ∀ f : FunEnv (Dialect (callsOf product) gas), Value f V s len 160) :
    ∃ t, ExecStmt (Dialect (callsOf product) gas) f V s (invoke len dst)
      (writeResult V (result codec z q w)) t .normal ∧ Loaded codec z q w dst s t := by
  rw [result]
  split
  · rename_i h
    obtain ⟨⟨_,hq⟩,hw⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨t,ok,hi,hr⟩ := issue hc he gas hs hd hw hm
    rw [h] at ho
    rw [← hr.status]
    refine ⟨t,invoke_run hi hr.count hp ho hn,hr.toFrame,hr.outside,?_⟩
    intro _ Q hQ
    rw [carried,hq,hw] at hQ
    exact hr.output _ hQ
  · rename_i h
    have h₀ := Bool.eq_false_iff.mpr h
    rw [h₀] at ho
    have hh : writeResult V ⟨false,z.failed⟩ = V := by
      unfold writeResult
      dsimp only
      rw [venv_set_eq_self ho,venv_set_eq_self hf]
    rw [hh]
    refine ⟨s,Step.ifFalse (localVar "out" 0 ho) rfl,Opening.Frame.refl s,fun _ _ => rfl,?_⟩
    intro hz Q hQ
    unfold carried at hQ
    split at hQ
    · rename_i ha
      exact False.elim (h (by rw [enabled,hz,Bool.true_and,ha]))
    contradiction

#assert_axioms result_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms issued_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke_total [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

