import Midfall.Compiler.Evaluator.Generate

/-! A single frame contains the live verification key, batching
challenge and every proof-side argument read by the symbolic run.
Instruction checks compare the actual deployed key bytes. -/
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


def Includes (l : Vm.Plan) (B : Bindings) (plan : PlannedQuotient)
    (ext : QuotientExternal) : Prop :=
  ext.frameBase ≤ vkBase l ∧ vkBase l + l.vk.len ≤ ext.frameEnd ∧
  offset l + 32*spanWords plan ≤ l.vk.len ∧
  ext.frameBase ≤ ySlot l ∧ ySlot l + 32 ≤ ext.frameEnd ∧
  ∀ p ∈ B.addresses, ext.frameBase ≤ p ∧ p+32 ≤ ext.frameEnd

instance (l : Vm.Plan) (B : Bindings) (plan : PlannedQuotient) (ext : QuotientExternal) :
    Decidable (Includes l B plan ext) := by unfold Includes; infer_instance

theorem Includes.region (h : Includes l B plan ext) :
    (ports l ext).Contains (stream l plan) := by
  unfold Includes at h
  simp only [Ports.Contains,ports,stream,Window.stop,Window.length]
  omega

theorem Includes.fixed (h : Includes l B plan ext)
    (hk : bytesAt s (vkBase l) l.vk.len = l.vk.bytes) :
    (stream l plan).Fixed s := by
  intro i hi
  have hb := h.2.2.1
  have size : l.vk.bytes.data.size = l.vk.len := by
    rw [← hk]
    simp [bytesAt,readBytes]
  change i < 32 * spanWords plan at hi
  change s.memory (vkBase l + offset l + i) =
    ((l.vk.bytes.extract _ _).data[i]?).getD 0
  rw [ByteArray.data_extract,Array.getElem?_extract,ite_eq_left (by omega),Nat.add_assoc,← hk]
  simp [bytesAt,readBytes,show offset l + i < l.vk.len by omega]

theorem Includes.live (h : Includes l B plan ext) (hs : Live l B m s)
    (same : SameFrame (ports l ext) s t) : Live l B m t := by
  obtain ⟨lo,hi,_,ylo,yhi,all⟩ := h
  constructor
  · intro p hp
    exact (same.load (all p hp).1 (all p hp).2).trans (hs.reads p hp)
  · exact (same.load ylo yhi).trans hs.y
  · rw [← hs.key]
    unfold bytesAt readBytes
    congr 2
    apply List.map_congr_left
    intro i hi'
    have := List.mem_range.mp hi'
    apply same <;> simp only [ports] <;> omega

theorem Includes.admit (h : Includes l B plan ext) (hs : Live l B m s)
    (cd : t.env.calldata = Request (ports l ext) s) (hf : free t ≤ (ports l ext).output) :
    Admitted (ports l ext) (stream l plan) t :=
  Evaluator.admit cd hf h.region (h.fixed hs.key)

theorem Includes.restores (h : Includes l B plan ext) (hs : Live l B m s)
    (cd : t.env.calldata = Request (ports l ext) s)
    (same : u.memory = (restored (ports l ext) t).memory) :
    Live l B m u :=
  (h.live hs (restored_frame cd)).restrict same

#assert_axioms Includes.region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Includes.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Includes.live [propext, Quot.sound] native []
#assert_axioms Includes.admit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Includes.restores [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

