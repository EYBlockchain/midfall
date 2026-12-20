import Midfall.Compiler.Evaluator.Arithmetic

/-!
A complete checked evaluator fixes the source, the exact copied frame,
the compact program in that source, and every returned selector index.
No operand correctness is assumed for arbitrary fallback calls.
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

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}

open Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR bytesAt)
open Midfall.Generator (PlannedQuotient)
open Vm.Execution (vkBase ySlot Live Covered checkResults inputFields windows resultSlot selectorSlot)
open Direct.Structured (Bindings Output folded)
variable {l : Vm.Plan} {B : Bindings} {O : Output} {m : Vm.Memory}
  {G : Type} {vk : VerifyingKey FrR G} {out : CertOut}
  {plan : PlannedQuotient} {ext : QuotientExternal} {es : Direct.Terms r}

open Vm.Execution (nativeRows specialize Addressed Cells simulate)

variable {gs : Vm.Rows} {ws : Cells}

open Midfall.Generator (quotientExternalMagic)


def uses (out : CertOut) (ext : QuotientExternal) : Bool :=
  match out.out.model.quotientExternal with
  | none => false
  | some x => x.frameBase == ext.frameBase && x.frameLen == ext.frameLen &&
    x.outputLen == ext.outputLen && x.magic == ext.magic

theorem uses_iff : uses out ext = true ↔ out.out.model.quotientExternal = some ext := by
  unfold uses
  split
  · simp [*]
  · rename_i x hx
    rw [hx]
    cases x
    cases ext
    simp [and_assoc]

def check (fuel : Nat) (vk : VerifyingKey FrR G) (out : CertOut)
    (B : Bindings) (O : Output) (ext : QuotientExternal) (src : Bytes) : Bool :=
  match out.out.plan.quotient with
  | none => false
  | some q =>
    uses out ext &&
    decide (ext.magic = quotientExternalMagic ∧ out.out.plan.sortedSimple.Nodup ∧
      Includes out.out.plan B q ext) &&
    checkShell fuel out ext q src && checkMath fuel vk out B O q

structure Certificate (n : Nat) (vk : VerifyingKey FrR G) (out : CertOut)
    (B : Bindings) (O : Output) (ext : QuotientExternal) (src : Bytes)
    (plan : PlannedQuotient) : Prop extends Shell out ext plan src where
  profile : out.out.model.quotientExternal = some ext
  selected : out.out.plan.quotient = some plan
  magic : ext.magic = quotientExternalMagic
  nodup : out.out.plan.sortedSimple.Nodup
  inputs : Includes out.out.plan B plan ext
  math : ∃ gs ws, Arithmetic n vk out B O plan gs ws

theorem check_sound (ok : check n vk out B O ext src = true) :
    ∃ plan, Certificate n vk out B O ext src plan := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i q hq
    simp only [Bool.and_eq_true,uses_iff,decide_eq_true_eq,checkMath_iff] at ok
    obtain ⟨⟨⟨hx,hm,hn,hi⟩,hs⟩,ha⟩ := ok
    exact ⟨_,checkShell_sound hs,hx,hq,hm,hn,hi,ha⟩

theorem Certificate.transfer {other : Bytes} {ts : List Parity.Token}
    (h : Certificate n vk out B O ext src plan)
    (ha : Parity.Scanned src ts) (hb : Parity.Scanned other ts) :
    Certificate n vk out B O ext other plan :=
  ⟨h.toShell.transfer ha hb,h.profile,h.selected,h.magic,h.nodup,h.inputs,h.math⟩

structure Answer (l : Vm.Plan) (m : Vm.Memory) (es : Direct.Terms r)
    (ext : QuotientExternal) (bs : List UInt8) : Prop where
  size : bs.length = ext.outputLen
  magic : wordFrom bs 0 = word ext.magic
  expected : wordFrom bs 32 = frWord (-folded es (m 0 (ySlot l)) none)
  ordered : ∀ (i : Nat) (hi : i < l.sortedSimple.length), wordFrom bs (64+32*i) =
    frWord (folded es (m 0 (ySlot l)) (some l.sortedSimple[i]))
  absent : ∀ k, k ∉ l.sortedSimple → folded es (m 0 (ySlot l)) (some k) = 0

theorem Answer.selector (h : Answer l m es ext bs) {k : Nat} (hk : k ∈ l.sortedSimple) :
    wordFrom bs (64+32*l.sortedSimple.idxOf k) =
    frWord (folded es (m 0 (ySlot l)) (some k)) := by
  have hi := List.idxOf_lt_length_iff.mpr hk
  rw [h.ordered _ hi,List.getElem_idxOf hi]

theorem Answer.of_payload (e : Vm.Execution.Delivered l B m s t es.toList)
    (hn : l.sortedSimple.Nodup)
    (h : Payload (ports l ext) (result (ports l ext) t) (coefficient (ports l ext) t) bs) :
    Answer l m es ext bs := by
  refine ⟨h.size,h.magic,h.expected.trans e.expected,?_,e.absent⟩
  intro i hi
  have hh := e.selectors _ (List.getElem_mem hi)
  rw [selectorSlot,hn.idxOf_getElem i hi] at hh
  exact (h.selectors _ hi).trans hh

theorem Certificate.answer (h : Certificate n vk out B O ext src plan)
    (hc : Direct.Structured.compile vk B.input = .ok O) (tri : Lagrange vk B m)
    (hn : Native vk B m = .ok es)
    (hs : Live out.out.plan B m s)
    (cd : t.env.calldata = Request (ports out.out.plan ext) s)
    (hf : free t ≤ (ports out.out.plan ext).output)
    (run : Evaluation (ports out.out.plan ext) (stream out.out.plan plan) (core out plan) t u) :
    ∃ bs, u.halted = some (.ret,bs) ∧ Answer out.out.plan m es ext bs := by
  cases run with
  | rejected bad _ => exact (bad (h.inputs.admit hs cd hf)).elim
  | returned _ same exec stop payload =>
    obtain ⟨_,_,math⟩ := h.math
    have live := h.inputs.restores hs cd same
    exact ⟨_,stop,.of_payload (math.correct hc tri hn live exec) h.nodup payload⟩

#assert_axioms uses_iff [propext, Quot.sound] native []
#assert_axioms check_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Answer.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Answer.of_payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.answer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

