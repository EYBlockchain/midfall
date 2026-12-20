import Midfall.Compiler.Coverage.Vm.TwoLeafInnerSetup

/-! A shared scalar and the full Lagrange basis at each domain imply exact public-query alignment and monomial downsizing. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Production (Downsize Joint canonical_setup shared aligned header aligned_iff pairCheck
  fullPairCheck)
open Production.PublicTest (Closed wide_setup wide_input wide_frame wide wideModel)

structure LinkedKeys (x y : Ceremony.Input) (q : DeciderRequest.Input)
    (l : Release.Pinned.Request) (m : Decider.Target → DeciderRequest.Model) : Prop where
  common : ∀ t, Production.Shared l.input (m t)
  downsized : ∀ t, Downsize l.input (m t)
  frames : x.frame = y.frame
  joint : ∀ t, Joint Backend.product (Ceremony.encode x) (DeciderRequest.encode q) l (m t)
  paired : pairCheck (Ceremony.encode x) (DeciderRequest.encode q) (some y.frame) = true
  full : fullPairCheck (Ceremony.encode x) (DeciderRequest.encode q) = true

theorem link_inputs {x y : Ceremony.Input} {τ : Fr r}
    (h : Closed x (Multiplicative.ofAdd τ)) (g : Closed y (Multiplicative.ofAdd τ))
    (hl : Seeded.Grid x.key) (ho : Seeded.Grid y.key)
    (bl : x.basis = Seeded.points x.key τ) (bo : y.basis = Seeded.points y.key τ)
    (hi : aligned (header x) (header y) = true) :
    LinkedKeys x y (wide y (some 4)) (x.typed (Multiplicative.ofAdd τ))
      (fun t => wideModel y (some 4) t (Multiplicative.ofAdd τ)) := by
  let s := Multiplicative.ofAdd τ
  let l := x.typed s
  let m := fun t => wideModel y (some 4) t s
  have hc (t : Decider.Target) : Production.Shared l.input (m t) :=
    shared (canonical_setup h.point) (wide_setup g.point (some 4) t)
      h.coherent (g.wide_coherent _ _) hi
  have hd (t : Decider.Target) : Downsize l.input (m t) :=
    Seeded.downsize (τ := τ) (hc t) hl ho bl bo
  have hf : x.frame = y.frame :=
    (hc .qvm).frames (canonical_setup h.point) (wide_setup g.point (some 4) .qvm)
  have hj (t : Decider.Target) : Joint Backend.product (Ceremony.encode x)
      (DeciderRequest.encode (wide y (some 4))) l (m t) :=
    ⟨h.typed,⟨_,_,Ceremony.decode_encode _,wide_input y (some 4),
      canonical_setup h.point,wide_setup g.point (some 4) t⟩,
      hc t,⟨_,h.query.trans (congrArg some hf),wide_frame _ _,g.measured⟩⟩
  have hp := (hj .qvm).recheck
  rw [show Production.requestQuery (DeciderRequest.encode (wide y (some 4))) =
    some y.frame from wide_frame _ _] at hp
  exact ⟨hc,hd,hf,hj,hp,(hj .qvm).full.mpr (hd .qvm)⟩

theorem link_grids {x y : Key} {τ : Fr r} {p : Ceremony.Point}
    (hp : p.bytes = g2foldToEip (Multiplicative.ofAdd τ))
    (hx : Seeded.Grid x) (hy : Seeded.Grid y)
    (hk : x.domain.k ≤ y.domain.k) :
    let a : Ceremony.Input := ⟨x,Seeded.points x τ,p,61,none⟩
    let b : Ceremony.Input := ⟨y,Seeded.points y τ,p,16,none⟩
    let q : DeciderRequest.Input := ⟨y,16,some 4,none,some (Seeded.points y τ,p)⟩
    LinkedKeys a b q (a.typed (Multiplicative.ofAdd τ))
      (fun t => (q.publicInput t (Seeded.points y τ) p).model (Multiplicative.ofAdd τ)) := by
  intro a b q
  have h := pinned hp (Seeded.setup hx τ) hx 61
  have g := pinned hp (Seeded.setup hy τ) hy 16
  exact link_inputs (x := a) (y := b) (τ := τ) h g hx hy rfl rfl
    (aligned_iff.mpr ⟨h.full,g.full,hk,rfl⟩)

#assert_axioms link_inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms link_grids [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
