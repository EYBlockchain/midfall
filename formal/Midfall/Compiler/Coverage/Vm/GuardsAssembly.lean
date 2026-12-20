import Midfall.Compiler.Coverage.Vm.GuardsCount
import Midfall.Compiler.Coverage.Assembly

/-! A bound for the complete guard prefix, derived from the native key independently of emitted syntax. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}



set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Reader (Group Rows)

theorem guards_count (hi : Initial v n b cs)
    (hb : bindings v δ l = some B) (hc : Direct.Structured.compile v B.input = .ok O) :
    O.guards.length ≤ 16896 := by
  obtain ⟨ds,hd,hm⟩ := Qvm.Emit.native_chunks hi
  have hh : ∀ c ∈ ds.toList, c.inputExpressionChunks.size ≤ 33 := by
    intro c hx
    exact hi.bound c.numChunks
      (hm.symm ▸ List.mem_map_of_mem (f := LogupChunkedArgument.numChunks) hx)
  have hl : ds.toList.length ≤ 16 := by
    rw [← List.length_map (f := LogupChunkedArgument.numChunks),← hm,
      Array.length_toList,hi.length]
    exact hi.dimensions.lookups
  have hg := Reader.groups hi _ hd
  let ps := B.input.le.toList.zip ds.toList
  have hp := (reader hb).list_bound hi (ps := ps)
    (fun p hx => ⟨hg _ (List.of_mem_zip hx).2,hh _ (List.of_mem_zip hx).2⟩) #[]
  have hn : ps.length ≤ 16 := by simp only [ps,List.length_zip]; omega
  have hk : Gives (Direct.Structured.compile v B.input) (fun u => u.guards.length ≤ 16896) := by
    unfold Direct.Structured.compile
    dsimp only
    unfold Direct.chunk at hd
    rw [hd]
    refine Gives.skip fun perm => ?_
    simp only [bind,Except.bind]
    refine Gives.step hp fun look hlook => Gives.skip fun _ => Gives.ok ?_
    exact hlook.trans (by omega)
  exact hk _ hc

#assert_axioms guards_count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Release Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Solidity.Bundle}

theorem Assembly.guards_count (h : Assembly q t gi b cs cfg B) :
    B.pieces.guards.length ≤ 16896 :=
  Writes.guards_count h.frame.initial h.plan.resolved h.plan.structured

theorem Assembly.writes_suitable (h : Assembly q t gi b cs cfg B) :
    Writes.Suitable B.base.output.out.plan B.reads B.pieces :=
  Writes.suitable h.frame.initial (by rw [h.frame.origin.metadata]; rfl)
    h.plan.resolved h.plan.structured

#assert_axioms Assembly.guards_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.writes_suitable [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
