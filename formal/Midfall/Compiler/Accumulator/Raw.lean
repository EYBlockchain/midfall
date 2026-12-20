import Midfall.Compiler.Accumulator.PointRun

/-! Read instance words at the ABI cursor even when the proof body or
a scalar will subsequently fail. The equations use calldataload with
zero extension. No successful proof or scalar decoding is a premise. -/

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

variable {iw : Array Word256} {i j n dst : Nat} {cd : Bytes}
  {q : Point} {src : U256}

def cursor (l : Vm.Plan) (i : Nat) := first l + 32*i

def rawWords (l : Vm.Plan) (n : Nat) (cd : Bytes) :=
  ((List.range n).map fun i => cdWord cd (cursor l i)).toArray

structure Raw (l : Vm.Plan) (offset : Nat) (s : EvmState) (iw : Array Word256) : Prop where
  size : iw.size = offset+12
  read : ∀ i, i < iw.size → wordFrom s.env.calldata (cursor l i) = iw.getD i 0

theorem raw (hc : s.env.calldata = cd.data.toList) (hn : n = offset+12) (l : Vm.Plan) :
    Raw l offset s (rawWords l n cd) := by
  refine ⟨by simp [rawWords,hn],?_⟩
  intro i hi
  have hin : i < n := by simpa [rawWords] using hi
  rw [hc,LoweringV3.VkWindow.wordFrom_cdWord]
  simp [rawWords,Array.getD,hin]

theorem decoded {G : Type} {codec : G1Codec G} {ms : List (Msg (Fr r) G)}
    (h : decodeCalldata (p := r) l.proofLayout n codec cd = some (ms,iw)) :
    iw = rawWords l n cd :=
  (decodeCalldata_facts _ _ _ _ _ _ h).2.2.2.2.2.2.2.2.2

theorem Raw.frame (h : Raw l offset s iw) (hf : Opening.Frame s t) : Raw l offset t iw :=
  ⟨h.size,fun i hi => by rw [hf.env,h.read i hi]⟩

theorem Raw.at (h : Raw l offset s iw) (hl : Layout l offset) (hi : i < iw.size) :
    wordFrom s.env.calldata (word (cursor l i)).toNat = iw.getD i 0 := by
  have h₁ := h.size
  have h₂ := hl.1
  rw [word_nat (by unfold cursor; omega),h.read i hi]

theorem cursor_shift (l : Vm.Plan) (i j : Nat) :
    word (cursor l i) + word (32*j) = word (cursor l (i+j)) := by
  rw [word_sum]
  congr 1
  unfold cursor
  omega

theorem Raw.two (h : Raw l offset s iw) (hl : Layout l offset) (hi : i+1 < iw.size) :
    TwoWords s (word (cursor l i)) (iw.getD i 0) (iw.getD (i+1) 0) := by
  constructor
  · rw [show (0 : U256) = word (32*0) from rfl,cursor_shift]
    exact h.at hl (by omega)
  · rw [show (32 : U256) = word (32*1) from rfl,cursor_shift]
    exact h.at hl hi

def AtPoint (s : EvmState) (src : U256) (q : Point) : Prop :=
  ∃ x y flag, AtCoord s src x ∧ AtCoord s (src+64) y ∧
    wordFrom s.env.calldata (src+128).toNat = flag ∧ q = point x y flag

theorem Raw.point (h : Raw l offset s iw) (hl : Layout l offset) (hi : i+4 < iw.size) :
    AtPoint s (word (cursor l i)) (readPoint iw i) := by
  refine ⟨_,_,_,⟨_,_, h.two (i := i) hl (by omega),rfl⟩,?_,?_,rfl⟩
  · rw [show (64 : U256) = word (32*2) from rfl,cursor_shift]
    exact ⟨_,_,h.two (i := i+2) hl (by omega),rfl⟩
  · rw [show (128 : U256) = word (32*4) from rfl,cursor_shift]
    exact h.at hl hi

theorem point_results (dst : Nat) (src : U256) (q : Point) :
    (pointDecl (c := c) (gas := gas)).rets.map (fun r =>
      ((pointEnv (c := c) (gas := gas) dst src (b2w q.ok) (b2w q.isId)).get r).getD
        (Dialect c gas).zero) = [b2w q.ok,b2w q.isId] := by
  rfl

theorem call_point {parent : FunEnv (Dialect c gas)} {es : List Expr}
    (hf : HasHelpers parent l offset)
    (hr : lookupFun f "load_acc_point" = some (pointDecl,parent))
    (ha : dst+128 ≤ 2^256) (h : AtPoint s src q)
    (he : EvalArgs (Dialect c gas) f V s es (.vals [word dst,src,56,7,word (2^56)] s)) :
    EvalExpr (Dialect c gas) f V s (ycall "load_acc_point" es)
      (.vals [b2w q.ok,b2w q.isId] (put s dst q)) := by
  obtain ⟨x,y,flag,hx,hy,hflag,rfl⟩ := h
  have hx := Step.callOk he hr rfl (run_point hf ha hx hy hflag) (Or.inl rfl)
  rw [point_results (c := c) (gas := gas) dst src (point x y flag)] at hx
  exact hx

#assert_axioms raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Raw.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_point [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

