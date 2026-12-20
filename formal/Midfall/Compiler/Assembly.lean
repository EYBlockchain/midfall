import Midfall.Compiler.Dispatch

/-! The two Yul blocks in the Solidity method have distinct lexical
environments. The second sees the value of the immutable via the
Solidity local `vk`. This module justifies the fused presentation of
the entry state for the following assembly proofs. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)
open Direct.Structured (Bindings Output guardBody guardText guardValid bindings)

open YulSemantics (hoist)
open Midfall.LoweringV3 (pfxAbiCond_of_facts pfxAbiBody_of_facts)

def front (v : Verifier) := Inline.inlineContractConstants v.head.constants v.first
def mainBlock (v : Verifier) := Inline.inlineContractConstants v.head.constants v.second

def Assembly (c : ExternalCalls) (g : ExternalGas) (v : Verifier) (addr : U256) (s : EvmState)
    (o : Bridge.Obs) : Prop :=
  ∃ W t r, ExecStmts (Bridge.Dialect c g) (top c g (front v)) [] s (front v) W t r ∧
    if r = .normal then
      At (top c g (mainBlock v)) s (pfxVkEnv addr) t (mainBlock v) o
    else o = ⟨committedState s t, r⟩

theorem Assembly.next {v : Verifier} {addr : U256} {o : Bridge.Obs}
    (hc : c.Functional) (hg : g.Functional) {t : EvmState}
    (he : ExecStmts (Bridge.Dialect c g) (top c g (front v)) [] s (front v) [] t .normal) :
    Assembly c g v addr s o ↔
      At (top c g (mainBlock v)) s (pfxVkEnv addr) t (mainBlock v) o := by
  constructor
  · rintro ⟨W, t', r, h, hx⟩
    obtain ⟨_, rfl, rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) h he
    exact hx
  · exact fun h => ⟨_, _, _, he, h⟩

theorem Assembly.stop {v : Verifier} {addr : U256} {o : Bridge.Obs}
    (hc : c.Functional) (hg : g.Functional) {t : EvmState}
    (he : ExecStmts (Bridge.Dialect c g) (top c g (front v)) [] s (front v) [] t .halt) :
    Assembly c g v addr s o ↔ o = ⟨committedState s t, .halt⟩ := by
  constructor
  · rintro ⟨W, t', r, h, hx⟩
    obtain ⟨_, rfl, rfl⟩ := ExecStmts.det (Bridge.dialect_deterministic hc hg) h he
    exact hx
  · exact fun h => ⟨_, _, _, he, h⟩

def firstBlock (endPos : Nat) : Body :=
  [.cond (pfxAbiCondNum endPos) (pfxRevertBody 0x1b99e37c)]

theorem first_open (n : Nat) (h : pfxAbiWord s.env.calldata n = 0) :
    ExecStmts (Bridge.Dialect c g) funs [] s (firstBlock n) [] s .normal :=
  Sequence.cons (Step.ifFalse (pfxAbiEv n).ev h)

theorem first_revert (n : Nat) (h : pfxAbiWord s.env.calldata n ≠ 0) :
    ExecStmts (Bridge.Dialect c g) funs [] s (firstBlock n) [] (reject s 0x1b99e37c) .halt :=
  Sequence.cons (Step.ifTrue (pfxAbiEv n).ev h (error_body funs _ _ _))

variable {n : Nat} {v : Verifier}

def Starts (v : Verifier) (n : Nat) : Prop :=
  front v = firstBlock n ∧ v.first.length = 1 ∧ topBinders v.first = [] ∧
    "vk" ∉ v.head.constants.map Prod.fst

theorem Starts.fuse (h : Starts v n) (addr : U256) :
    v.body addr = front v ++ (bindVk addr ++ mainBlock v) := by
  have hl : DisjointNames v.head.constants v.first := by
    simp [DisjointNames, h.2.2.1]
  have hk : DisjointNames v.head.constants (bindVk addr) := by
    intro x hx
    change x ∈ ["vk"] at hx
    rw [List.mem_singleton.mp hx]; exact h.2.2.2
  rw [Source.Verifier.body, List.append_assoc, cut hl, cut hk]
  rfl

theorem fused (h : Starts v n) (addr : U256) (o : Bridge.Obs)
    (hc : c.Functional) (hg : g.Functional) :
    Assembly c g v addr s o ↔ BodyRun c g (v.body addr) s o := by
  rw [body_cut, h.fuse addr]
  have hf : top c g (front v ++ (bindVk addr ++ mainBlock v)) = top c g (mainBlock v) := by
    rw [h.1]; rfl
  rw [hf]
  by_cases hx : pfxAbiWord s.env.calldata n = 0
  · have he (f : FunEnv (Bridge.Dialect c g)) :
        ExecStmts (Bridge.Dialect c g) f [] s (front v) [] s .normal := by
      rw [h.1]; exact first_open _ _ _ hx
    rw [Assembly.next s hc hg (he _), At.step s hc hg (he _)]
    exact (At.step s hc hg (Sequence.cons (bind_addr _ s addr))).symm
  · have he (f : FunEnv (Bridge.Dialect c g)) :
        ExecStmts (Bridge.Dialect c g) f [] s (front v) [] (reject s 0x1b99e37c) .halt := by
      rw [h.1]; exact first_revert _ _ _ hx
    rw [Assembly.stop s hc hg (he _), At.done s hc hg (he _)]

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

theorem front_guard (hp : PfxFacts R) (hf : v.first = abiGuardBlock R.model)
    (ht : v.head.constants = R.consts) :
    Starts v R.pv.proofLayout.proofEnd := by
  refine ⟨?_, by rw [hf]; rfl, by rw [hf]; rfl, ?_⟩
  · unfold front
    rw [hf, ht]
    change [YulSemantics.Stmt.cond (pfxAbiCond R.model R.consts)
      (pfxAbiBody R.model R.consts)] = _
    rw [pfxAbiCond_of_facts hp, pfxAbiBody_of_facts hp]; rfl
  · rw [ht]
    intro hx
    obtain ⟨⟨x, w⟩, he, rfl⟩ := List.mem_map.mp hx
    simp only [Render.consts, constTableOf, List.mem_filter, Bool.and_eq_true,
      bne_iff_ne] at he
    exact he.2.1 rfl

#assert_axioms Starts.fuse [propext, Classical.choice, Quot.sound] native []
#assert_axioms fused [propext, Classical.choice, Quot.sound] native []
#assert_axioms front_guard [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
