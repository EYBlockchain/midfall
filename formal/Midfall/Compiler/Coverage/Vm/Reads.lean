import Midfall.Compiler.Coverage.Vm.Rows

/-! Relate the logical VM valuation and the concrete verifier memory. The absolute and symbolic versions both use the very same checked binding for each native input. A separate plan for the symbolic proof retains concrete addresses for the executing verifier. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

variable {v : Key} {n b j k : Nat} {cs : Array Nat} {s : Streams}
  {u : Slot} {f : Vm.Frame} {m l : VerifierMemoryLayout} {d : Data}
  {x y : Halo2VerifyingKey} {rows : Gates}

open Midfall.CheckedGenerator.Direct.Structured
  (Bindings bindings bindings_ok bindings_read address load)
open Midfall.CheckedGenerator.Vm.Execution (physical Addressed)
open Vk.Relative (Located symbolic)

variable {a w : Vm.Plan} {B : Bindings} {δ : FrR}

theorem member {xs : List Vm.Term} {ps : List Nat} {z : Vm.Term} {p : Nat}
    (h : xs.mapM address = some ps) (hz : z ∈ xs) (he : address z = some p) :
    p ∈ ps := by
  induction xs generalizing ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs,hqs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hz with rfl | hm
    · rw [he] at hq
      cases hq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hqs hm)

theorem binding_cell (hb : bindings v δ a = some B) (hu : u ∈ querySlots v.cs) :
    (queryLayout a).ptr u ∈ B.addresses := by
  have hw := (bindings_read hb).1
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp (bindings_ok hb).1
  obtain ⟨ps,hp,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hi : i.read u ∈ i.cells v.cs :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u,hu,rfl⟩))
  apply member hp hi
  change i.read = _ at hw
  rw [hw]
  rfl

/-- The VM's lookup environment can be symbolic. Its runtime memory and
the native binding are always physical. -/
structure Relocated (v : Key) (a w : Vm.Plan) : Prop where
  ready : Ready v (Vm.frame w)
  physical_eq : ∀ u ∈ querySlots v.cs,
    physical w (memKey (Vm.alloc (Vm.frame w) u)) = (queryLayout a).resolve u

theorem Relocated.addressed (hr : Relocated v a w) (hb : bindings v δ a = some B)
    (hd : Direct.compileGates v.cs v.cs.gates.toList = some rows)
    (h : Initial v n b cs) : Addressed w B rows := by
  intro g hg u hu
  have hm := (stream_of_direct h hr.ready hd).reads _ hg u hu
  have hp := hr.physical_eq _ hm
  rw [(bindings_ok hb).2.1 _ hm] at hp
  dsimp only
  rw [hp,(hr.ready.at hm).2.2,(bindings_read hb).1]
  exact ⟨rfl,rfl,binding_cell hb hm,rfl⟩

theorem public_address (a : Vm.Plan) :
    physical a (memKey (.token qMemInstanceEval)) = some (pn a.memory.instanceEvalMptr) := rfl

theorem allocation (h : Ready v f) (hu : u ∈ querySlots v.cs) {p : QuotientMem}
    (hp : Vm.lookup f u = .ok (.mem p)) : Vm.alloc f u = p := by
  have ha := (h.at hu).1
  rw [hp] at ha
  cases ha
  rfl

theorem relative (h : Initial v n b cs)
    (ha : Vm.frame a = input (schedule v b cs) x a.memory k)
    (hw : Vm.frame w = input (schedule v b cs) y (symbolic m) j)
    (hm : w.memory = a.memory) (hl : Located a.memory) :
    Relocated v a w := by
  have hr := ready_relative h y m j
  refine ⟨hw.symm ▸ hr,?_⟩
  intro u hu
  rw [queryLayout,ha,hw]
  rcases index h hu with ⟨i,hi⟩ | hpub
  · rw [allocation hr hu (relative_lookup hi ..),index_resolve hi,
      Vk.Relative.physical_address w (hi.bound.trans h.evals),hm,Vk.Relative.concrete_cell hl]
  · subst u
    rw [allocation hr hu (public_lookup ..),public_resolve,public_address,hm]

theorem absolute (h : Initial v n b cs)
    (ha : Vm.frame a = input (schedule v b cs) x a.memory k)
    (hn : Narrow (schedule v b cs) a.memory) : Relocated v a a := by
  have hr := ready_absolute h x hn k
  refine ⟨ha.symm ▸ hr,?_⟩
  intro u hu
  rw [queryLayout,ha]
  rcases index h hu with ⟨i,hi⟩ | hpub
  · have hb := (of_decide_eq_true (show decide
        (pn a.memory.thetaMptr + Vk.Relative.offset i < 2^32 ∧
         (pn a.memory.thetaMptr + Vk.Relative.offset i) % 32 = 0) = true from hn.fit hi.bound)).1
    rw [allocation hr hu (literal_lookup hi x hn.loc _),index_resolve hi,memKey,
      Nat.mod_eq_of_lt hb,Vk.Relative.concrete_cell hn.loc]
    rfl
  · subst u
    rw [allocation hr hu (public_lookup ..),public_resolve,public_address]

end Qvm

#assert_axioms Qvm.member [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.binding_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Relocated.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.public_address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.allocation [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.absolute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

