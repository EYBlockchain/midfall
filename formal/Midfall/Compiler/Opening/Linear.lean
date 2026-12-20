import Midfall.Compiler.Opening.PointFacts

/-!
Convert quotient words into the exact final source query, including
the linear combination of proof limbs and selector commitments, its
coefficient order, labels and the sign of the opening evaluation.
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

open Direct.Structured (folded)
variable {G : Type} {vk : VerifyingKey FrR G} {codec : G1Codec G} {generator : G}
    {tr : Trace G} {a : Algebra G} {inst : Array FrR} {k : Tail G} {es : Direct.Terms r}
    {p : Program} {o : CertOut} {l : Vm.Plan} {b : Bindings} {body : Source.Body}
    {before s : EvmState} {m : Memory} {pub : FrR} {e : Weights.Openings FrR}

structure ScalarFacts (m : Memory) (vk : VerifyingKey FrR G)
    (o : CertOut) (tr : Trace G) (a : Algebra G) (es : Direct.Terms r) (k : Tail G) : Prop where
  x : (wordAt (pn o.out.plan.memory.xMptr)).eval m = a.x
  omega : (wordAt (header o.out.plan .omega)).eval m = vk.domain.omega
  omegaInv : (wordAt (header o.out.plan .omegaInv)).eval m = vk.domain.omegaInv
  x1 : (x1At o.out.plan).eval m = k.x1
  x2 : (x2At o.out.plan).eval m = k.x2
  x3 : (x3At o.out.plan).eval m = k.x3
  x4 : (x4At o.out.plan).eval m = k.x4
  split : (wordAt (splitSlot o)).eval m = a.splittingFactor
  factor : (wordAt (splitSlot o+32)).eval m = 1 - a.xn
  result : name m (resultSlot o.out.plan) = -folded es tr.y none
  coeff : ∀ j ∈ o.out.plan.sortedSimple,
    (wordAt (selectorSlot o.out.plan j)).eval m = folded es tr.y (some j)

theorem scalar_facts (ha : Addresses vk o e) (hm : ScalarMemory m s pub k)
    (hv : Live codec generator vk o tr a es k before s) :
    ScalarFacts m vk o tr a es k := by
  have h := ha.1
  simp only [scalarInputs,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map] at h
  obtain ⟨⟨⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩,hs⟩,_⟩ := h
  refine ⟨hm.word h₀.1 hv.x,hm.word h₁.1 hv.omega,hm.word h₂.1 hv.omegaInv,
    hm.word h₃.1 hv.x1,hm.word h₄.1 hv.x2,hm.word h₅.1 hv.x3,hm.word h₆.1 hv.x4,
    hm.word h₇.1 hv.quotient.split,hm.word h₈.1 hv.quotient.factor,?_,?_⟩
  · rw [name_cast m (lt_trans (by decide) h₉.1) h₉.2]
    exact hm.word h₉.1 hv.quotient.scalar
  exact fun j hj => hm.word (hs j hj).1 (hv.quotient.coefficient j hj)

theorem ScalarFacts.rotates {u : Rename G}
    (h : ScalarFacts m vk o tr a es k) (hx : u.x = a.x) :
    Rotates m (rotation vk o.out.plan) u :=
  Domain.rotation ⟨h.x.trans hx.symm,h.omega,h.omegaInv⟩

theorem ScalarFacts.limbs (h : ScalarFacts m vk o tr a es k) (n : Nat) :
    ((List.range n).map (limb o)).map (fun e => e.2.eval m) =
      Fold.limbPowers a.xn a.splittingFactor n := by
  simp only [Fold.limbPowers,limb,List.map_map,Function.comp_def,Vm.Execution.times_eval,
    fullPower_eval,h.factor,h.split]

theorem ScalarFacts.linear (h : ScalarFacts m vk o tr a es k) (n : Nat) :
    (Opening.linear o n).map (fun e => e.2.eval m) =
      Fold.limbPowers a.xn a.splittingFactor n ++
      Fold.coeffs (Fold.linearizationFold tr.y es.toList).1 o.out.plan.sortedSimple := by
  rw [Opening.linear,List.map_append,h.limbs,List.map_map,Fold.coeffs]
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h.coeff j hj

variable [Group G]

theorem fixed_read {f : Nat → G} {p : Nat} {xs : Array G}
    (h : (slots p xs.size).map f = xs.toList) {j : Nat} (hj : j < xs.size) :
    f (p+128*j) = Fold.fixedAt xs j := by
  have he := congrArg (fun zs => zs[j]?) h
  simp only [slots,List.getElem?_map,List.getElem?_range hj,Option.map_some,
    Array.getElem?_toList,Array.getElem?_eq_getElem hj,Option.some.injEq] at he
  rw [he,Fold.fixedAt,Array.getElem?_eq_getElem hj,Option.getD_some]

theorem PointFacts.linear (h : PointFacts codec generator vk tr a o.out.plan k e s)
    (ha : Addresses vk o e) :
    (linPoint vk o).map (fun entry => pointMemory codec s entry.1) =
      a.quotientLimbComs.toList ++ o.out.plan.sortedSimple.map (Fold.fixedAt vk.fixedCommitments) := by
  rw [linPoint,Opening.linear,List.map_append]
  congr 1
  · simpa only [slots,limb,List.map_map,Function.comp_def] using h.limbs
  · rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact fixed_read h.fixed (ha.2.2.2.1 j hj)

theorem linear_query (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hs : ScalarFacts m vk o tr a es k) :
    let u := rename ⟨codec,m,pointMemory codec s⟩ vk o a.x
    u.query (linearImage o.out.plan) =
      Fold.linearQuery vk.fixedCommitments a.quotientLimbComs a.x tr.y a.xn
        a.splittingFactor es.toList o.out.plan.sortedSimple := by
  simp only [Rename.query,linearImage,rename,Rename.scale,mul_one,sourceLabel,Rename.ref,
    hs.result,hp.linear ha,Fold.linearQuery,hn.limbs,labels]
  rw [linPoint,hs.linear]
  rfl

#assert_axioms linear_query [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
