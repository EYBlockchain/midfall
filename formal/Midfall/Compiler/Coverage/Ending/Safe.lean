import Midfall.Compiler.Coverage.Ending.Position
import Midfall.Compiler.Coverage.Flow.Survive

/-! Keep the digest and carried points live through parsing, interpolation and the quotient. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Ending

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned site)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Flow (Site Cell disjoint cells fields_free spare_append public_spared buf Zone Taken)
open Midfall.CheckedGenerator.Parser (Spared preamble Effect Away instanceOffsets startWords)

theorem protected_events {p n : Nat} (hv : z.v ≤ p)
    (hc : ∀ y ∈ cells z.all, disjoint (p,n) y) : Spared p n z.events := by
  have hh : z.positions.length = z.n := by simp [Site.positions,instanceOffsets]
  have hl := z.start_bound
  unfold Site.beginN at hl
  rw [Site.events,Parser.preamble]
  refine spare_append (spare_append ?_ (z.path.spares (x := (p,n)) hv hc))
    (by simp [Spared,Effect.spares])
  refine spare_append (spare_append ?_ (public_spared _ _ (by omega)))
    (by simp [Spared,Effect.spares])
  simp [Spared,startWords,Effect.spares,Away]
  omega

theorem protected_point {p : Nat} (h1 : z.t + 576 ≤ p) (h2 : p + 128 ≤ z.t + 832) :
    Spared p 128 z.events := by
  have hl := z.v_le
  apply protected_events (by omega)
  intro y hy
  have hb := z.packed_perm.symm.mem_iff.mp hy
  rw [Site.packed,List.mem_append,List.mem_append] at hb
  rcases hb with (hy|hy)|hy
  · simp only [Site.low,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [disjoint,Away] <;> omega
  · have hv := ((fields_free z.evals z.s.evals.length).bounds _ hy).1
    unfold Site.evals at hv
    exact Or.inl (by dsimp only; omega)
  · have hv := (z.high_ok.bounds _ hy).1
    have he := z.evals_le
    exact Or.inl (by dsimp only; omega)

theorem safe_parser (ho : Origin z l cfg) (hx : 992 ≤ z.bytes)
    (he : Parser.expected vk l pv = z.events) :
    Accumulator.ParserSafe l (Parser.expected vk l pv) := by
  have ha := ho.addresses
  simp only [Accumulator.ParserSafe,Accumulator.lhs,Accumulator.rhs,
    ha.accLhs,ha.accRhs,ha.vk,pn_offset,he]
  refine ⟨protected_events le_rfl ?_,protected_point (by omega) (by omega),
    protected_point (by omega) (by omega)⟩
  intro y hy
  have := (z.reserve.bounds _ hy).1
  exact Or.inl (by dsimp only; omega)

theorem safe_middle (ho : Origin z o.out.plan cfg) (hx : 992 ≤ z.bytes)
    (ht : Taken z pv) (hr : Middle.returnEnd o ≤ z.v) :
    Accumulator.MiddleSafe o (Weights.config o.out.plan pv) := by
  have ha := ho.addresses
  have hv := z.v_le
  have he := z.edge_low
  simp only [Accumulator.MiddleSafe,Accumulator.lhs,Accumulator.rhs,ho.weights ht,
    ha.accLhs,ha.accRhs,ha.vk,pn_offset]
  exact ⟨Zone.safe (by unfold Zone; omega) ho hr _,Zone.safe (by unfold Zone; omega) ho hr _,
    Zone.safe (by unfold Zone; omega) ho hr _⟩

end Ending


#assert_axioms Ending.protected_events [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.protected_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.safe_parser [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.safe_middle [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
