import Midfall.Compiler.Coverage.Vm.TwoLeafModel
import Midfall.Compiler.Coverage.Vm.TwoLeafCompressed
import Midfall.Compiler.Production.TestProfile

/-! Bind the public test setup, including the exact generated frame, to the paired request and response checks. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Production.PublicTest (Closed)

noncomputable def ceremony : Ceremony.Input := ⟨key,basis,publicPoint,16,none⟩

theorem closed_of_setup {x : Ceremony.Input} {s : G2fold}
    (hs : x.Represents s) (h : Setup x.key x.basis s)
    (hg : Seeded.Grid x.key) : Closed x s :=
  Production.PublicTest.closed hs h.sum h.consistent ⟨h.full,hg.size⟩

theorem pinned {k : Key} {xs : List G₁z} {s : G2fold} {p : Ceremony.Point}
    (hs : p.bytes = g2foldToEip s) (h : Setup k xs s) (hg : Seeded.Grid k)
    (n : Nat) : Closed ⟨k,xs,p,n,none⟩ s :=
  closed_of_setup (x := ⟨k,xs,p,n,none⟩) hs h hg

theorem closed_setup : Closed ceremony scaled := pinned publicPoint_bytes setup grid 16

theorem generated_pair {k : Key} {xs : List G₁z} {s : G2fold} {p : Ceremony.Point}
    {n : Nat} (h : Closed ⟨k,xs,p,n,none⟩ s) (t : Decider.Target) (fuel : Nat) :
    let q : DeciderRequest.Input := ⟨k,n,some 4,none,some (xs,p)⟩
    DeciderRequest.generate fuel (DeciderRequest.encode q) t =
      (Decider.generate fuel ((q.publicInput t xs p).model s) t).map
        (fun j => (some (Ceremony.Input.mk k xs p n none).frame,j)) :=
  h.wide_generate (some 4) t fuel

theorem generation_eq (t : Decider.Target) (fuel : Nat) :
    DeciderRequest.generate fuel (DeciderRequest.encode input) t =
      (Decider.generate fuel (model t) t).map (fun j => (some ceremony.frame,j)) :=
  generated_pair (k := key) (xs := basis) (p := publicPoint) (n := 16) closed_setup t fuel

theorem query_pair (k : Key) (xs : List G₁z) (p : Ceremony.Point) (n : Nat) :
    let q : DeciderRequest.Input := ⟨k,n,some 4,none,some (xs,p)⟩
    Production.requestQuery (DeciderRequest.encode q) = some (Ceremony.Input.mk k xs p n none).frame :=
  Production.PublicTest.wide_frame ⟨k,xs,p,n,none⟩ (some 4)

theorem request_query :
    Production.requestQuery (DeciderRequest.encode input) = some ceremony.frame :=
  query_pair key basis publicPoint 16

#assert_axioms pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms query_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms closed_of_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms closed_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms generation_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_query [propext, Classical.choice, Quot.sound] native []




end Midfall.CheckedGenerator.Coverage.TwoLeaf
