import Midfall.Compiler.Evaluator.Copy

/-!
Compact return representation. Selector indices are zero-based in
memory and follow the two fixed words in returndata. Reads outside
the returned span play no role in the representation proof.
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


structure Payload (d : Ports) (value : U256) (coeff : Nat → U256) (bs : List UInt8) : Prop where
  size : bs.length = d.outputLen
  magic : wordFrom bs 0 = word d.magic
  expected : wordFrom bs 32 = value
  selectors : ∀ i < d.count, wordFrom bs (64+32*i) = coeff i

structure Ended (floor : Nat) (s t : EvmState) : Prop where
  state : t = {s with memory := t.memory, activeWords := t.activeWords, halted := t.halted}
  below : ∀ i < floor, t.memory i = s.memory i

theorem Frame.stop (h : Frame floor s t) (tag : HaltKind) (bs : List UInt8) :
    Ended floor s {t with halted := some (tag,bs)} :=
  ⟨congrArg (fun x : EvmState => {x with halted := some (tag,bs)}) h.state,h.below⟩

theorem Ended.pre (h : Ended floor t u) (first : Frame floor s t) : Ended floor s u :=
  ⟨h.state.trans (congrArg (fun x : EvmState =>
    {x with memory := u.memory, activeWords := u.activeWords, halted := u.halted}) first.state),
    fun i hi => (h.below i hi).trans (first.below i hi)⟩

theorem Ended.world (h : Ended floor s t) : Bridge.WorldEq s t := by
  rw [h.state]
  simp [Bridge.WorldEq]

theorem byte_read (mem : Nat → UInt8) (hi : i < n) :
    byteFrom (readBytes mem p n) i = mem (p+i) := by
  simp [byteFrom,List.getD,readBytes,hi]

theorem word_read (mem : Nat → UInt8) (hi : i+32 ≤ n) :
    wordFrom (readBytes mem p n) i = loadWord mem (p+i) := by
  unfold wordFrom loadWord
  apply Midfall.Yul.Word.foldl_congr
  intro j hj acc
  have := List.mem_range.mp hj
  rw [byte_read _ (by omega),Nat.add_assoc]

def result (d : Ports) (s : EvmState) := loadWord s.memory d.expected
def coefficient (d : Ports) (s : EvmState) (i : Nat) :=
  loadWord s.memory (d.selectors+32*i)

structure Packed (d : Ports) (s t : EvmState) : Prop where
  writes : Writes d.output d.outputLen s t
  magic : loadWord t.memory d.output = word d.magic
  expected : loadWord t.memory (d.output+32) = result d s
  selectors : ∀ i < d.count, loadWord t.memory (d.output + 64 + 32*i) = coefficient d s i

theorem Packed.payload (h : Packed d s t) (fit : d.Fits) :
    Payload d (result d s) (coefficient d s) (readBytes t.memory d.output d.outputLen) := by
  unfold Ports.Fits at fit
  constructor
  · simp [readBytes]
  · rw [word_read _ (by omega),Nat.add_zero,h.magic]
  · rw [word_read _ (by omega),h.expected]
  · intro i hi
    rw [word_read _ (by omega),← Nat.add_assoc,h.selectors i hi]

def tagged (d : Ports) (s : EvmState) := Permissions.written s d.output (word d.magic)

def firstTwo (d : Ports) (s : EvmState) := moved (tagged d s) (d.output+32) d.expected

theorem firstTwo_writes (d : Ports) (s : EvmState) : Writes d.output 64 s (firstTwo d s) :=
  (Writes.store d.output (word d.magic) s).append
    (moved_writes (tagged d s) (d.output+32) d.expected)

theorem packed (fit : d.Fits)
    (h : Copy (d.output+64) d.selectors d.count (firstTwo d s) t) : Packed d s t := by
  unfold Ports.Fits at fit
  constructor
  · rw [show d.outputLen = 64 + 32*d.count from fit.2.1]
    exact (firstTwo_writes d s).append h.writes
  · rw [h.writes.load (by omega)]
    unfold firstTwo
    rw [(moved_writes _ _ _).load (by omega)]
    exact Midfall.Yul.Word.loadWord_storeWord_same _ _ _
  · rw [h.writes.load (by omega),firstTwo,moved_load]
    exact (Writes.store _ _ _).load (by omega)
  · intro i hi
    rw [h.words i hi]
    exact (firstTwo_writes d s).load (by omega)

#assert_axioms Ended.pre [] native []
#assert_axioms Ended.world [propext] native []
#assert_axioms word_read [propext, Quot.sound] native []
#assert_axioms Packed.payload [propext, Quot.sound] native []
#assert_axioms packed [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

