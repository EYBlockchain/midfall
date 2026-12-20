import Midfall.Compiler.Evaluator.Finish

/-!
Executable entry tests. Equality of each guarded word implies equality
of all bytes read by the control stream, including unaligned loads.
Failures revert before any instruction can depend on a mismatched word.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}


def Quiet (s t : EvmState) : Prop := t = {s with activeWords := t.activeWords}

theorem Quiet.mem (h : Quiet s t) : t.memory = s.memory := by rw [h]

theorem Quiet.env (h : Quiet s t) : t.env = s.env := by rw [h]

theorem Quiet.frame (h : Quiet s t) (floor : Nat) : Frame floor s t :=
  ⟨h.trans (by rw [h.mem]),fun _ _ => by rw [h.mem]⟩

theorem Quiet.trans (h : Quiet s t) (k : Quiet t u) : Quiet s u :=
  Eq.trans k (congrArg (fun x : EvmState => {x with activeWords := u.activeWords}) h)

inductive Tested (floor : Nat) (f : FunEnv (machine impl))
    (s : EvmState) (b : Body) (ok : Prop) : Prop
  | pass {t : EvmState} : ok →
    ExecStmts (machine impl) f [] s b [] t .normal → Quiet s t → Tested floor f s b ok
  | fail {t : EvmState} : ¬ ok →
    ExecStmts (machine impl) f [] s b [] t .halt → Ended floor s t →
    t.halted = some (.revert,[]) → Tested floor f s b ok

def aborted (s : EvmState) : EvmState :=
  {touchMemory s 0 0 with halted := some (.revert,[])}

def reject : Body := [.exprStmt (.builtin .revert [num 0,num 0])]

theorem reject_exec (support : Supports floor impl) (f : FunEnv (machine impl)) (s : EvmState) :
    ExecStmt (machine impl) f [] s (.block reject) [] (aborted s) .halt := by
  refine Sequence.scope (Sequence.cons (.exprStmtHalt
    (.builtinHalt (.argsCons (.argsCons .argsNil .lit) .lit) (support ⟨?_,?_⟩)))) rfl
  · exact Or.inl rfl
  · rfl

theorem test_exec {e : Expr Op} {ok : Prop} (support : Supports floor impl)
    (eval : EvalExpr (machine impl) f [] s e (.vals [w] t))
    (quiet : Quiet s t) (hw : w = 0 ↔ ok) :
    Tested floor f s [.cond e reject] ok := by
  by_cases he : w = 0
  · exact .pass (hw.mp he) (Sequence.cons (.ifFalse eval he)) quiet
  · exact .fail (mt hw.mpr he) (Sequence.cons (.ifTrue eval he (reject_exec support f t)))
      (((quiet.frame floor).trans (Frame.touch _ _ 0 0)).stop _ _) rfl

theorem compare_exec {x : Expr Op} (support : Supports floor impl)
    (eval : EvalExpr (machine impl) f [] s x (.vals [w] t))
    (quiet : Quiet s t) (p : Nat) :
    Tested floor f s [guardZero (.builtin .eq [x,num p])] (w = word p) := by
  have he : EvalExpr (machine impl) f [] s (.builtin .eq [x,num p])
      (.vals [b2w (w = word p)] t) :=
    .builtinOk (.argsCons (.argsCons .argsNil .lit) eval) (support ⟨True.intro,rfl⟩)
  apply test_exec (e := .builtin .iszero [.builtin .eq [x,num p]]) (w := b2w (b2w (w = word p) = 0)) support
    (.builtinOk (.argsCons .argsNil he) (support ⟨True.intro,rfl⟩)) quiet
  by_cases h : w = word p <;> simp [b2w,h]

def free (s : EvmState) : Nat := (loadWord s.memory 64).toNat

theorem memory_exec (support : Supports floor impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (s : EvmState) :
    Tested floor f s [guardMemory d] (free s ≤ d.output) := by
  have h := load support (.num [] 64) (Or.inl rfl) (by decide) f s
  apply test_exec (e := .builtin .gt [.builtin .mload [num 64],num d.output])
    (w := b2w ((word d.output).ult (loadWord s.memory 64))) support
    (.builtinOk (.argsCons (.argsCons .argsNil .lit) h) (support ⟨True.intro,rfl⟩)) rfl
  simp [free,b2w,BitVec.ult,word_nat fit.output]

def Length (d : Ports) (s : EvmState) : Prop := word s.env.calldata.length = word d.frameLen

theorem size_exec (support : Supports floor impl) (f : FunEnv (machine impl))
    (s : EvmState) (d : Ports) :
    Tested floor f s [guardSize d] (Length d s) :=
  compare_exec (x := .builtin .calldatasize []) (w := word s.env.calldata.length) (t := s) support
    (.builtinOk .argsNil (support ⟨True.intro,rfl⟩)) rfl d.frameLen

theorem word_exec (support : Supports d.output impl) (fit : d.Fits) (ha : d.Contains a)
    (hi : i < a.count) (f : FunEnv (machine impl)) (s : EvmState) :
    Tested d.output f s [guardWord a i] (loadWord s.memory (a.base + 32*i) = a.atWord i) := by
  have hp := fit.word_in_frame ha hi
  have h := load support (.num [] (a.base+32*i)) (.inr (.inr (.inr hp))) (by omega) f s
  have he := compare_exec support h rfl (a.atWord i).toNat
  rwa [show word (a.atWord i).toNat = a.atWord i by simp [word]] at he

theorem words_exec (support : Supports d.output impl) (fit : d.Fits) (ha : d.Contains a)
    (f : FunEnv (machine impl)) (s : EvmState) (is : List Nat) (his : ∀ i ∈ is, i < a.count) :
    Tested d.output f s (is.map (guardWord a))
      (∀ i ∈ is, loadWord s.memory (a.base+32*i) = a.atWord i) := by
  induction is generalizing s with
  | nil => exact .pass (by simp) .seqNil rfl
  | cons i is ih =>
    simp only [List.map_cons,List.forall_mem_cons] at his ⊢
    cases word_exec support fit ha his.1 f s with
    | fail bad run frame stop =>
      exact .fail (fun h => bad h.1) (.seqStop (Sequence.singleton run) (by decide)) frame stop
    | @pass t ok run quiet =>
      have tail := ih t his.2
      rw [quiet.mem] at tail
      cases tail with
      | pass ks rs qs =>
        exact .pass ⟨ok,ks⟩ (.seqCons (Sequence.singleton run) rs) (quiet.trans qs)
      | fail bad rs frame stop =>
        exact .fail (fun h => bad h.2) (.seqCons (Sequence.singleton run) rs)
          (frame.pre (quiet.frame _)) stop

theorem guards_exec (support : Supports d.output impl) (fit : d.Fits) (ha : d.Contains a)
    (f : FunEnv (machine impl)) (s : EvmState) :
    Tested d.output f s (guards a) (a.Fixed s) := by
  rw [show a.Fixed s = a.Matches s from propext ⟨Window.Fixed.matches,Window.Matches.fixed⟩]
  simpa only [guards,Window.Matches,List.mem_range] using
    words_exec support fit ha f s (List.range a.count) (fun _ hi => List.mem_range.mp hi)

#assert_axioms reject_exec [propext, Quot.sound] native []
#assert_axioms test_exec [propext, Quot.sound] native []
#assert_axioms compare_exec [propext, Quot.sound] native []
#assert_axioms memory_exec [propext, Quot.sound] native []
#assert_axioms size_exec [propext, Quot.sound] native []
#assert_axioms word_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms words_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms guards_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

