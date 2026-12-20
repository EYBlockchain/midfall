import Midfall.Compiler.Initialize

/-! The Direct gate portion, including the entire state setup. The data
which the Solidity generator prints is also the input to Write.emit. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

open Midfall.CheckedGenerator.Fold

def gatePrefix (l : Layout) (gs : Gates) (yp : Nat) : List Write :=
  initializeAt l yp ++ gateWrites l gs (l.count - gs.length) gs

def contribution (l : Layout) (gs : Gates) (read : Slot → FrR) (y : FrR) : Acc :=
  fun b => y^(l.count - gs.length) * bucket b (linearizationFold y (evalRows read gs)).1

variable {c : ExternalCalls} {gas : ExternalGas}
  (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))

theorem prefix_correct {l : Layout} {gs : Gates} {read : Slot → FrR}
    {s : EvmState} {yp : Nat} {y : FrR} (ok : l.Valid gs) (hy : l.free yp)
    (mem : Ready l gs (heap s) read) (challenge : heap s yp = frWord y) :
    ∃ t, ExecStmts (Dialect c gas) funs V s ((gatePrefix l gs yp).map Write.emit) V t .normal ∧
      StateOK l gs read y (contribution l gs read y) t := by
  refine ⟨_, run_correct funs V _ _, ?_⟩
  rw [gatePrefix, run_append]
  have start := initialized ok hy mem challenge
  have le := ok.2.2.2.2.1
  have h := start.gates ok (l.count - gs.length) gs (by omega) (fun _ hm => hm)
  have eq : contribution l gs read y =
      gateResult (fun _ => 0) read y (l.count - gs.length) gs := by
    funext b
    rw [contribution, gateResult, (reference _ _ _).1, zero_add]
  rwa [eq]

def finalWrite (l : Layout) (dest : Nat) : Write := ⟨dest, .neg (.load l.state)⟩

theorem finish_correct {l : Layout} {gs : Gates} {dest : Nat} {total : FrR}
    {s : EvmState} (ok : l.Valid gs) (hd : l.free dest)
    (main : heap s l.state = frWord total) :
    ∃ t, ExecStmt (Dialect c gas) funs V s (finalWrite l dest).emit V t .normal ∧
      heap t dest = frWord (-total) ∧
      ∀ b ∈ l.buckets, heap t (l.bucket b) = heap s (l.bucket b) := by
  have bound : (finalWrite l dest).dst < 2^256 := by
    have := hd.2.1
    change dest < _
    omega
  have hs : (word l.state).toNat = l.state :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (ok.within
      (Layout.bucket_internal (b := none) (by simp [Layout.buckets]))))
  refine ⟨_, Write.exec funs V _ _, ?_, ?_⟩
  · refine (Write.stored _ s bound).trans ?_
    simp only [finalWrite, Tree.eval, hs, main, neg_word]
  · intro b hb
    have sep := (Layout.bucket_internal hb).apart hd
    exact Write.frame _ _ bound _ (Or.symm sep)

#assert_axioms prefix_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
