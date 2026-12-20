import Midfall.Compiler.Constructor.Span
import Midfall.Compiler.Sequences

/-!
An exact word-store and memory-copy calculus for the probe assembly.
Each run names the entire written interval and preserves every byte
outside it. The same interface covers explicit stores and zeroing loops.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

structure Wrote (s t : EvmState) (p : Nat) (xs : List Nat) : Prop extends Frame s t where
  span : Span t p xs
  outside : Outside s t p (32*xs.length)

def Writes (c : ExternalCalls) (g : ExternalGas) (f : FunEnv (Dialect c g))
    (V : VEnv (Dialect c g)) (s : EvmState) (b : Body) (p : Nat) (xs : List Nat) : Prop :=
  ∃ t, ExecStmts (Dialect c g) f V s b V t .normal ∧ Wrote s t p xs

def Bounded (xs : List Nat) := ∀ x ∈ xs, x < 2^256

def Bound {c : ExternalCalls} {g : ExternalGas} (V : VEnv (Dialect c g)) := VEnv.get V "scratch" = some (word scratch)

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}
variable {xs ys : List Nat}

theorem word_nat (h : n < 2^256) : (word n).toNat = n := Nat.mod_eq_of_lt h

theorem Wrote.empty (s : EvmState) (p : Nat) : Wrote s s p [] :=
  ⟨Frame.refl _,Span.empty _ _,fun _ _ => rfl⟩

theorem Wrote.append (h : Wrote s t p xs) (k : Wrote t u (p+32*xs.length) ys) :
    Wrote s u p (xs ++ ys) := by
  refine ⟨h.toFrame.trans k.toFrame, ?_, ?_⟩
  · exact (h.span.outside k.outside (Or.inl (le_refl _))).append k.span
  · rw [List.length_append,Nat.mul_add]
    exact outside_join h.outside k.outside

theorem Writes.append {a b : Body} (h : Writes c g f V s a p xs)
    (k : ∀ t, Writes c g f V t b (p+32*xs.length) ys) :
    Writes c g f V s (a ++ b) p (xs ++ ys) := by
  obtain ⟨t,ha,hw⟩ := h
  obtain ⟨u,hb,hu⟩ := k t
  exact ⟨u,Sequence.append ha hb,hw.append hu⟩

theorem add_eval {x y : Expr}
    (hx : EvalExpr (Dialect c g) f V s x (.vals [word p] s))
    (hy : EvalExpr (Dialect c g) f V s y (.vals [word q] s)) :
    EvalExpr (Dialect c g) f V s (.builtin .add [x,y]) (.vals [word (p+q)] s) := by
  rw [show word (p+q) = word p + word q from BitVec.ofNat_add _ _]
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) hx) rfl

theorem addr_eval (h : Bound V) (i : Option Nat) :
    EvalExpr (Dialect c g) f V s (addr i) (.vals [word (scratch + i.getD 0)] s) := by
  cases i with
  | none => exact Step.var h
  | some n => exact add_eval (p := scratch) (Step.var h) (number_eval _ _ _ n)

def store (s : EvmState) (p x : Nat) : EvmState :=
  {touchMemory s p 32 with memory := storeWord s.memory p (word x)}

theorem store_wrote (s : EvmState) (p : Nat) (hx : n < 2^256) :
    Wrote s (store s p n) p [n] := by
  refine ⟨⟨WorldEq.refl _,rfl,rfl⟩,⟨?_⟩,?_⟩
  · change ByteArray.mk (readBytes (storeWord s.memory p (word n)) p 32).toArray = _
    rw [LoweringV3.PcsRows.readBytes_storeWord_32, word_nat hx, words_single, Array.toArray_toList]
  · intro i hi
    change i < p ∨ p+32 ≤ i at hi
    exact ite_eq_right (by omega)

theorem run_store {ptr value : Expr}
    (hp : EvalExpr (Dialect c g) f V s ptr (.vals [word p] s))
    (hv : EvalExpr (Dialect c g) f V s value (.vals [word n] s))
    (hn : p < 2^256) :
    ExecStmt (Dialect c g) f V s (.exprStmt (.builtin .mstore [ptr,value]))
      V (store s p n) .normal := by
  have he : (Dialect c g).Builtin .mstore [word p,word n] s
      (.ok [] (store s (word p).toNat n)) := rfl
  rw [word_nat hn] at he
  exact Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hv) hp) he)

theorem run_put (h : Bound V) (i : Nat) {e : Expr}
    (he : EvalExpr (Dialect c g) f V s e (.vals [word n] s))
    (hi : scratch + 32*i < 2^256) (hn : n < 2^256) :
    Writes c g f V s [put i e] (scratch+32*i) [n] :=
  ⟨_,Sequence.cons (run_store (addr_eval h (some (32*i))) he hi),store_wrote _ _ hn⟩

theorem run_write (h : Bound V) (s : EvmState) (i : Nat) (hb : Bounded xs)
    (hi : scratch + 32*(i+xs.length) ≤ 2^256) :
    Writes c g f V s (write xs i) (scratch+32*i) xs := by
  induction xs generalizing i s with
  | nil => exact ⟨s,Step.seqNil,Wrote.empty _ _⟩
  | cons x xs ih =>
    rw [List.length_cons] at hi
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hb
    refine Writes.append (run_put h i (number_eval f V s x) (by omega) hx) ?_
    intro t
    rw [show scratch + 32*i + 32*[x].length = scratch + 32*(i+1) by simp [Nat.mul_add,Nat.add_assoc]]
    exact ih t (i+1) ht (by omega)

def move (s : EvmState) (dst src n : Nat) : EvmState :=
  {touchMemory2 s dst n src n with memory := copyWithin s.memory dst src n}

theorem move_wrote (h : Span s q xs) (p : Nat) (hn : n = 32*xs.length) :
    Wrote s (move s p q n) p xs := by
  subst n
  refine ⟨⟨WorldEq.refl _,rfl,rfl⟩,⟨?_⟩,?_⟩
  · refine Eq.trans ?_ h.bytes
    unfold bytesAt
    change ByteArray.mk (readBytes (copyWithin s.memory p q (32*xs.length)) p _).toArray = _
    rw [Blocks.EcPairing.readBytes_copyWithin_window _ _ _ _ _ _ (le_refl _) (le_refl _),
      Nat.sub_self,Nat.add_zero]
  · intro i hi
    exact ite_eq_right (by omega)

theorem run_copy (h : Bound V) {off : Nat} {src : Option Nat}
    (hw : Span s (scratch+src.getD 0) xs)
    (hd : scratch + off < 2^256) (hs : scratch+src.getD 0 < 2^256) (hn : n < 2^256)
    (len : n = 32*xs.length) :
    Writes c g f V s [copy off src n] (scratch+off) xs := by
  let p := scratch + off
  let q := scratch + src.getD 0
  have he : (Dialect c g).Builtin .mcopy [word p,word q,word n] s
      (.ok [] (move s (word p).toNat (word q).toNat (word n).toNat)) := rfl
  rw [word_nat (n := p) hd, word_nat (n := q) hs,word_nat hn] at he
  refine ⟨_, Sequence.cons (Step.exprStmt (Step.builtinOk ?_ he)), move_wrote hw _ len⟩
  exact Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (number_eval f V s n))
    (addr_eval h src)) (addr_eval h (some off))

#assert_axioms run_write [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_copy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
