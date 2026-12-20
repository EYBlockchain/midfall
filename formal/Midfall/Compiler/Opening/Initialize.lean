import Midfall.Compiler.Opening.Restore

/-!
Derive the initial symbolic heap and mask/inverse tables from the
post-quotient cut. Neither inverse values nor canonical output words
are additional premises. The inverse bank is populated at zero too.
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

variable {G : Type} {vk : VerifyingKey FrR G} {codec : G1Codec G} {generator : G}
    {tr : Trace G} {a : Algebra G} {inst : Array FrR} {k : Tail G} {es : Direct.Terms r}
    {p : Program} {o : CertOut} {l : Vm.Plan} {b : Bindings} {body : Source.Body}
    {before s : EvmState} {m : Memory} {pub : FrR} {e : Weights.Openings FrR}

theorem prepared_inverses (ha : Addresses vk o e)
    (hv : Live codec generator vk o tr a es k before s) (pub : FrR) (p : Program)
    {u : Rename G} (hx : u.x = a.x) :
    let l := o.out.plan
    let M := fullMemory s pub k (p.rows vk l) (x3At l)
    ∀ row ∈ p.rows vk l, row.inverse.eval M = ((row.guard (x3At l)).eval M)⁻¹ := by
  have hs := scalar_facts ha (full_memory s pub k (p.rows vk o.out.plan) (x3At o.out.plan)) hv
  have ht := scalar_facts ha (plain_memory s pub k) hv
  exact inverse_at _ (hs.rotates hx) (ht.rotates hx) (hs.x3.trans ht.x3.symm) (fun _ => rfl)

variable [Group G]

theorem prepared_context (ha : Addresses vk o e)
    (hv : Live codec generator vk o tr a es k before s) (pub : FrR) (p : Program) :
    (p.ctx vk o.out.plan).Holds (p.inputs vk o codec s pub k) s := by
  let ι := p.inputs vk o codec s pub k
  have hm : ScalarMemory ι.scalar s pub k := full_memory _ _ _ _ _
  have hs := scalar_facts ha hm hv
  constructor
  · intro q t hqt
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hqt
    cases he
    have hi' : i < k.qEvals.length := hv.count.symm ▸ List.mem_range.mp hi
    have hq : (qAt i).eval ι.scalar = k.qEvals[i] := by
      rw [qAt,Term.eval,hm.proof,List.getElem?_eq_getElem hi',Option.getD_some]
    exact (hv.qEvals i _ (List.getElem?_eq_getElem hi')).trans (congrArg frWord hq.symm)
  · intro x y hxy
    rcases List.mem_append.mp hxy with h | h
    · exact hm.x1.masks hs.x1 h
    · exact hm.x4.masks hs.x4 h
  · intro x y hxy
    obtain ⟨row,hr,he⟩ := List.mem_map.mp hxy
    cases he
    exact prepared_inverses ha hv pub p (u := rename ι vk o a.x) rfl row hr

variable [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

theorem ready (ha : Addresses vk o e) (hn : Counts vk tr a inst e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hv : Live codec generator vk o tr a es k before s) (pub : FrR) (p : Program) :
    Ready (p.inputs vk o codec s pub k) s s (initial vk o e) := by
  let ι := p.inputs vk o codec s pub k
  have hm : ScalarMemory ι.scalar s pub k := full_memory _ _ _ _ _
  refine ⟨Frame.refl s,?_⟩
  intro q c hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hq
      rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · rfl
      · exact hv.offset
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
    cases he
    obtain ⟨y,hy⟩ := scalar_stored hn hv _ hi
    exact hm.canonical (ha.1 _ hi).1 hy
  · obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
    cases he
    rw [Cell.Holds,sumPoint_unit]
    exact hp.seen _ hi

structure Interprets (ι : Inputs G) (u : Rename G) (vk : VerifyingKey FrR G)
    (o : CertOut) (p : Program) (generator : G) (k : Tail G) : Prop where
  basis : Basis ι u (linPoint vk o)
  rotates : Rotates ι.scalar (rotation vk o.out.plan) u
  x1 : PowerTable ι.scalar 2 k.x1
  x2 : (x2At o.out.plan).eval ι.scalar = k.x2
  x3 : (x3At o.out.plan).eval ι.scalar = k.x3
  x4 : PowerTable ι.scalar 3 k.x4
  n : nSets o.out.plan = k.qEvals.length
  q : Table ι.scalar k.qEvals
  inverses : ∀ row ∈ p.rows vk o.out.plan, row.inverse.eval ι.scalar =
    ((row.guard (x3At o.out.plan)).eval ι.scalar)⁻¹
  fCom : ι.point (pn o.out.plan.memory.fComMptr) = k.fCom
  base : ι.point (header o.out.plan .g1Base) = generator
  pi : ι.point (pn o.out.plan.memory.piMptr) = k.pi

omit [Module (ZMod r) (Additive G)] in
theorem interprets (ha : Addresses vk o e)
    (hp : PointFacts codec generator vk tr a o.out.plan k e s)
    (hv : Live codec generator vk o tr a es k before s) (pub : FrR) (p : Program) :
    let ι := p.inputs vk o codec s pub k
    Interprets ι (rename ι vk o a.x) vk o p generator k := by
  let ι := p.inputs vk o codec s pub k
  have hm : ScalarMemory ι.scalar s pub k := full_memory _ _ _ _ _
  have hs := scalar_facts ha hm hv
  exact ⟨basis_inputs _ _ _ _ _ _ _ _,hs.rotates rfl,hm.x1,hs.x2,hs.x3,hm.x4,
    hv.count.symm,hm.proof,prepared_inverses ha hv pub p (u := rename ι vk o a.x) rfl,
    hp.fCom,hp.base,hp.pi⟩

#assert_axioms prepared_context [propext, Classical.choice, Quot.sound] native []
#assert_axioms ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms interprets [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
