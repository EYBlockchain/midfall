import Midfall.Compiler.Opening.Program

/-!
Expose the facts actually checked by the PCS validator. All of these
are static checks on the key, the layout and the parsed block.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

variable {G : Type} {vk : VerifyingKey FrR G} {o : CertOut} {b : Bindings}
  {p : Program} {e : Weights.Openings FrR} {body : Source.Body} {l : Vm.Plan}
  {out : Heap} {gs : List Term}

structure Generated (vk : VerifyingKey FrR G) (o : CertOut)
    (e : Weights.Openings FrR) (p : Program) : Prop where
  source : (image vk o.out.plan e).queries = .ok p.qs
  groups : constructIntermediateSets slotEq p.qs = .ok (p.cm,p.ps)
  terms : build (linPoint vk o) (weights 2 p.width) (buckets p.cm p.ps.size) p.ps =
    some p.joint

theorem option_ok {A : Type} {a : A} {x : Except Fault A}
    (h : x.toOption = some a) : x = .ok a := by
  cases x <;> cases h
  rfl

theorem generated (h : generate vk o e = some p) : Generated vk o e p := by
  obtain ⟨qs,hq,hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨cm,ps⟩,hc,hz⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨z,he,hf⟩ := Option.bind_eq_some_iff.mp hz
  cases hf
  exact ⟨option_ok hq,option_ok hc,he⟩

structure Valid (p : Program) (vk : VerifyingKey FrR G) (l : Vm.Plan)
    (out : Heap) (gs : List Term) : Prop where
  guards_eq : gs = guards (p.rows vk l) (x3At l)
  lhs : ∃ q, pointAt out (pn l.memory.pairingLhsMptr) = some q ∧
    samePoint q (unitPoint (pn l.memory.piMptr)) = true
  rhs : ∃ q, pointAt out (pn l.memory.pairingRhsMptr) = some q ∧
    samePoint q (p.rhs vk l) = true
  g2 : kept out (header l .g2Base) = true
  negSG2 : kept out (header l .negSG2Base) = true

theorem valid (h : p.valid vk l out gs = true) : Valid p vk l out gs := by
  unfold Program.valid at h
  split at h
  · rename_i left right hl hr
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1,⟨left,hl,h.1.1.1.2⟩,⟨right,hr,h.1.1.2⟩,h.1.2,h.2⟩
  contradiction

structure Certificate (vk : VerifyingKey FrR G) (o : CertOut) (b : Bindings)
    (body : Source.Body) (p : Program) : Prop extends Generated vk o (symbols vk o.out.plan b) p where
  profile : Weights.check vk o.out.plan b = true
  addresses : Addresses vk o (symbols vk o.out.plan b)
  zero : rejectedAtZero p.qs = true
  shape : Shape p.joint (nSets o.out.plan)
  trace : ∃ out gs, p.test vk o (symbols vk o.out.plan b) body = some (out,gs) ∧
    Valid p vk o.out.plan out gs

theorem checked (h : check vk o b body = true) : ∃ p, Certificate vk o b body p := by
  unfold check at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,ha⟩,h⟩ := h
  split at h
  · contradiction
  rename_i p he
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨hz,hs⟩,h⟩ := h
  split at h
  · rename_i out gs ht
    exact ⟨p,generated he,hp,ha,hz,Joint.valid_sound hs,⟨out,gs,ht,valid h⟩⟩
  contradiction

theorem sameCoefficient_sound {a b : Term} (h : sameCoefficient a b = true) (m : Memory) :
    a.eval m = b.eval m := by
  simp only [sameCoefficient,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with rfl | h
  · rfl
  exact Vm.equivalent_sound h.2 m

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

theorem samePoint_sound {xs ys : Point} (h : samePoint xs ys = true) (ι : Inputs G) :
    sumPoint ι xs = sumPoint ι ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [samePoint]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨j,b⟩ := y
      simp only [samePoint,Bool.and_eq_true,beq_iff_eq] at h
      rw [sumPoint,sumPoint,h.1.1,sameCoefficient_sound h.1.2,ih h.2]

theorem Ready.kept {ι : Inputs G} {s t : EvmState} {a : Nat}
    (hr : Ready ι s t out) (hk : Opening.kept out a = true) :
    bytesAt t a 256 = bytesAt s a 256 := by
  unfold Opening.kept at hk
  split at hk
  · exact hr.live _ (.keep 256) (Vm.Execution.lookup_mem ‹_›)
  contradiction

#assert_axioms checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms samePoint_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
