import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.ReferencePacket

/-! The original generator's certification pass accepts every emitted arithmetic stream. This proof executes the reference interpreter for every possible seed, including the one computed from the actual VK, and proves exact exhaustion of the program. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Ref

open Midfall.Generator.QuotientCertify

variable {m n t : QuotientRefMemory} {x y : QVMFr} {p : QuotientMem}
  {d a base j k pc fuel : Nat} {pre post : List Nat}
  {ops ops' : List Arithmetic.Op} {u : Arithmetic.Op} {pool : List Word256}
  {xs ys zs : List QVMFr} {v : FrR} {f : Vm.Frame} {e : Direct.Expr FrR}
  {g r₀ : QuotientExpr}

variable {q : QuotientProgramPlan} {sf : SelectorFoldPlan}
  {i : QuotientIdentity} {parts : QuotientIdentityParts} {item : QuotientProgramItem}
  {items : List QuotientProgramItem} {a : QuotientProgramBuild} {rows : Gates}
  {key : Key} {w : Arithmetic.Candidate}

variable {z : PlannedQuotient} {i' : Vk.Inputs} {s : Streams} {δ : FrR}

theorem checked_items (h : Evidence key f rows parts) (hq : q = choice f.meta_ parts)
    (hi : items ⊆ q.items) (hp : Placed a.consts base (items.flatMap constants))
    (pre : List Nat) (j : Nat) (m : QuotientRefMemory) :
    ∃ n, let bs := pre ++ bytes (program q.selectorFold base items)
         certifyItemWalk.go q a bs items j pre.length m = .ok (bs.length,n) := by
  induction items generalizing pre base j m with
  | nil => exact ⟨m,by simp only [program,bytes,List.flatMap_nil,List.append_nil,certifyItemWalk.go]⟩
  | cons p items ih =>
    rw [List.flatMap_cons] at hp
    let part := bytes (packet q.selectorFold base p)
    let post := bytes (program q.selectorFold (base + (constants p).length) items)
    obtain ⟨n,hx⟩ := advance h hq (hi List.mem_cons_self) hp.left pre post items j m
    obtain ⟨t,ht⟩ := ih (fun _ ha => hi (List.mem_cons_of_mem _ ha)) hp.right
      (pre ++ part) (j+1) n
    refine ⟨t,?_⟩
    dsimp only at ht ⊢
    rw [List.append_assoc] at ht
    rw [program,bytes_append]
    exact hx.trans ht

theorem item_walk (h : Evidence key f rows parts) (hq : z.plan = choice f.meta_ parts)
    (hb : z.build = build z.plan) (m : QuotientRefMemory) :
    ∃ n, certifyItemWalk z.plan z.build (qvmBytesToNats z.build.bytes) m =
      .ok ((qvmBytesToNats z.build.bytes).length,n) := by
  have hp : Placed z.build.consts 0 (z.plan.items.flatMap constants) := by
    rw [hb]; exact Placed.all _
  have hw := (assembled h.emitted h.linked h.ready h.exact hq hb).1
  have hx : qvmBytesToNats z.build.bytes =
      bytes (program z.plan.selectorFold 0 z.plan.items) := by rw [hb]; exact exact_bytes hw
  rw [hx]
  exact checked_items h hq (List.Subset.refl _) hp [] 0 m

theorem certificate (h : Evidence key f rows parts) (hq : z.plan = choice f.meta_ parts)
    (hb : z.build = build z.plan) (vk : Halo2VerifyingKey) :
    certifyQuotientProgram z.plan z.build vk = .ok () := by
  obtain ⟨_,hr⟩ := item_walk h hq hb
    (quotientRefMemoryNew (certifyProgramSeed z.plan z.build vk))
  simp only [certifyQuotientProgram,hr,bind,Except.bind,bne_self_eq_false,Bool.false_eq_true,ite_false]

theorem prepared (h : Prepared i' δ s parts w) (hq : z.plan = w.plan)
    (hb : z.build = w.build) (vk : Halo2VerifyingKey) :
    certifyQuotientProgram z.plan z.build vk = .ok () := by
  obtain ⟨rows,he⟩ := h.evidence
  exact certificate he (hq.trans h.plan) (by rw [hb,hq,h.build]) vk

end Ref

end Emit

end Qvm

#assert_axioms Qvm.Emit.Ref.checked_items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.item_walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.certificate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.prepared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

