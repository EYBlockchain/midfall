import Midfall.Compiler.DirectSyntax
import Midfall.Compiler.KeyConstructor
import Midfall.Compiler.Scope.Clean

/-! Relate the assembly inside the parsed Solidity program to an
independently supplied typed target. The input to the parser consists
of the two actual UTF-8 files. Constants are checked as a complete
ordered table. Neither a substring witness nor a fixture AST suffices. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Source

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics YulSemantics.EVM
open Midfall.LoweringV2 Midfall.Generator.Certified

/-- The fixed Solidity local between the first and second blocks. -/
def bindVk (address : U256) : Body :=
  [.letDecl ["vk"] (some (.lit (.number address.toNat)))]

def Verifier.body (v : Verifier) (address : U256) : Body :=
  Inline.inlineContractConstants v.head.constants (v.first ++ bindVk address ++ v.second)

def Verifier.smoke (v : Verifier) : Body :=
  Inline.inlineContractConstants v.head.constants v.probe

/-- Check binding and arities against the declarations visible at each
site, including nested functions introduced by Direct lowering. -/
def clean (cs : Table) (b : Body) : Bool :=
  Scope.clean cs b

/-- The inliner tracks function returns as well as parameters. Check
    the exact set of names used in the distribution rule. -/
def cutSafe (cs : Table) (b : Body) : Bool :=
  (topBinders b).all fun x => !(cs.map Prod.fst).contains x

def wellScoped (v : Verifier) : Bool :=
  cutSafe v.head.constants (v.first ++ bindVk 0 ++ v.second) &&
  clean v.head.constants v.probe && clean v.head.constants v.first &&
  Scope.main v.head.constants v.second &&
  !Inline.inlineExhaustedAt Inline.inlineFuel v.head.constants
    (v.first ++ bindVk 0 ++ v.second)

def xSlot (o : CertOut) := LoweringV3.cAddr o.out.plan.memory.xMptr
def quotientSlot (o : CertOut) := LoweringV3.cAddr o.out.plan.memory.quotientMptr

def Addresses (o : CertOut) (cs : Table) : Prop :=
  cs.lookup "X_MPTR" = some (xSlot o) ∧
  cs.lookup "QUOTIENT_MPTR" = some (quotientSlot o) ∧
  cs.lookup "r" = none ∧ cs.lookup "FR_MODULUS" = some Assumptions.r ∧
  xSlot o + 32 ≤ 2^256 ∧ quotientSlot o + 64 ≤ 2^256

instance (o : CertOut) (cs : Table) : Decidable (Addresses o cs) := by
  unfold Addresses
  infer_instance

def pins (o : CertOut) (v : Verifier) : Prop :=
  let vk := o.out.plan.vk
  let m := o.out.model
  v.head.payload = vk.len ∧ v.head.runtime = vk.runtimeLen ∧
  v.head.codehash = (expectedVkCodehashOf vk).toNat ∧
  v.head.buildId = m.buildId.toNat ∧ v.head.constants = constTableOf m ∧
  m.embeddedVk.isNone = true ∧ m.quotientExternal.isNone = true ∧
  wellScoped v = true ∧ Addresses o v.head.constants

instance (o : CertOut) (v : Verifier) : Decidable (pins o v) := by
  unfold pins
  dsimp only
  infer_instance

def compare (o : CertOut) (target : Body) (v : Verifier) : Bool :=
  decide (pins o v) && SyntaxEq.stmtsBeq v.first (abiGuardBlock o.out.model) &&
    SyntaxEq.stmtsBeq v.second target

def check (o : CertOut) (target : Body) : Bool :=
  let src := sources o
  Key.check src.2 o.out.plan.vk &&
    match verifier src.1 with
    | some v => compare o target v
    | none => false

structure Linked (o : CertOut) (target : Body) (v : Verifier) : Prop where
  keyOk : Key.check (sources o).2 o.out.plan.vk = true
  parsed : verifier (sources o).1 = some v
  pinned : pins o v
  guard : v.first = abiGuardBlock o.out.model
  main : v.second = target

theorem checked {o : CertOut} {target : Body} (h : check o target = true) :
    ∃ v, Linked o target v := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hk, hv⟩ := h
  split at hv
  · rename_i v hparse
    simp only [compare, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨v, hk, hparse, hv.1.1, SyntaxEq.stmtsBeq_eq _ _ hv.1.2,
      SyntaxEq.stmtsBeq_eq _ _ hv.2⟩
  · cases hv

variable {o : CertOut} {target : Body} {v : Verifier}

theorem Linked.table (h : Linked o target v) :
    v.head.constants = constTableOf o.out.model := h.pinned.2.2.2.2.1

theorem Linked.wrapper (h : Linked o target v) (a q : U256) :
    wrapperLocals o.out.model a q = bindVk a := by
  obtain ⟨_, _, _, _, _, he, hq, _⟩ := h.pinned
  simp only [wrapperLocals, he, ↓reduceIte, Option.isNone_iff_eq_none.mp hq]
  rfl

theorem Linked.body (h : Linked o target v) (a q : U256) :
    v.body a = Inline.inlineContractConstants (constTableOf o.out.model)
      (abiGuardBlock o.out.model ++ wrapperLocals o.out.model a q ++ target) := by
  rw [Verifier.body, h.guard, h.main, h.table, h.wrapper]

theorem Linked.vm {pv : PlanView} (h : Linked o (mainAsmRaw pv o.out.model) v) (a q : U256) :
    v.body a = asmOf pv o.out.model a q := h.body a q

theorem Linked.key_runs (h : Linked o target v)
    (c : ExternalCalls) (g : ExternalGas) (s : EvmState) :
    ∃ t, Key.Runs c g (sources o).2 s .halt t ∧
      t.halted = some (.ret, o.out.plan.vk.runtimeBytes.data.toList) :=
  ⟨_, Key.runs h.keyOk s, Key.deposited _ _⟩

#assert_axioms checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Linked.body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Linked.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Linked.key_runs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Source
