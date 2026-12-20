import Midfall.Compiler.Coverage.Vm.Weighted
import Midfall.Compiler.Coverage.SyntaxLiteralDirect

/-! The same typed prefix and native weighted rows accepted by Direct.parse inhabit the Solidity round-trip grammar. -/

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

open Direct (Layout Gates gatePrefix initializeAt powerStep setPrime chain clear
  addTo gateWrites tree pool coefficients)

variable {p : Layout} {gs rs : Gates} {q : Option Nat} {yp : Nat}

namespace Printed

theorem expression (h : Printed p gs) (e : Direct.Expr FrR)
    (hs : ∀ s ∈ Vm.slots e, Word (p.ptr s))
    (hc : ∀ x ∈ coefficients e, x ∈ pool gs) :
    Shape (2*Qvm.depth e) (tree p gs e) := by
  induction e with
  | constant x =>
    rw [tree]
    split
    next hx =>
      have hu := hc x (by simp [coefficients,hx])
      have hb := (Direct.pool_bound h.valid.1 hu).2.1
      have := h.const
      exact ⟨⟨by unfold Layout.constPtr; omega,hb⟩,by simp [depth,Qvm.depth]⟩
    next => exact ⟨trivial,by simp [depth,Qvm.depth]⟩
  | simpleSelector => exact ⟨trivial,by simp [tree,depth,Qvm.depth]⟩
  | slot s => exact ⟨hs _ List.mem_cons_self,by simp [depth,tree,Qvm.depth]⟩
  | negated _ ih =>
    have ha := ih hs hc
    exact ⟨ha.1,by have := ha.2; rw [tree,depth,Qvm.depth]; omega⟩
  | sum a b ih jh | product a b ih jh =>
    simp only [Vm.slots,coefficients,List.forall_mem_append] at hs hc
    obtain ⟨ha,ha'⟩ := ih hs.1 hc.1
    obtain ⟨hb,hb'⟩ := jh hs.2 hc.2
    exact ⟨⟨ha,hb⟩,by rw [tree,depth,Qvm.depth]; omega⟩

theorem gates (h : Printed p gs) (hn : rs.length + d ≤ p.count)
    (hs : ∀ r ∈ rs, r ∈ gs) : Valid 258 (gateWrites p gs d rs) := by
  induction rs with
  | nil => simp [Valid,gateWrites]
  | cons g rs ih =>
    rw [gateWrites,Valid,List.forall_mem_cons]
    rw [List.length_cons] at hn
    have hg := hs _ List.mem_cons_self
    refine ⟨h.add (h.valid.2.2.2.2.2.2 g hg) (by omega) (d := 256) ?_ (by decide),
      ih (by omega) (fun _ hu => hs _ (List.mem_cons_of_mem _ hu))⟩
    have hslot : ∀ s ∈ Vm.slots g.2, Word (p.ptr s) :=
      fun s hm => ⟨h.slots g hg _ hm,(Direct.slot_bound h.valid.1 hg hm).2.2.1⟩
    exact (h.expression _ hslot (fun _ hu => Direct.mem_pool.mpr ⟨g,hg,hu⟩)).mono
      (by have := h.height g hg; omega)

theorem initial (h : Printed p gs) (hy : Word yp) : Valid 258 (gatePrefix p gs yp) := by
  rw [gatePrefix,Valid,List.forall_mem_append]
  have := h.valid.2.2.2.2.1
  exact ⟨(h.init hy).mono (by decide),h.gates (by omega) fun _ hr => hr⟩

theorem certificate {u : Direct.Build}
    (h : Printed u.layout u.gs) (hy : Word u.yp) (hd : Word u.dest)
    (ha : ∀ a ∈ B.addresses, Word a) (hs : Suitable l B O)
    (hn : u.layout.count = u.gs.length + O.terms.size)
    (he : u.families.lines = (Callback.weighted u.layout O.terms.toList).map Write.text) :
    Syntax.LiteralDirect.Certificate u (Callback.weighted u.layout O.terms.toList) := by
  have hm := h.middle ha (ts := O.terms.toList) (by simp [hn]) hs.terms
  exact ⟨he,(h.initial hy).mono (by decide),hm.mono (by decide),(h.last hd).mono (by decide)⟩

end Printed

#assert_axioms Printed.expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.gates [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.certificate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

