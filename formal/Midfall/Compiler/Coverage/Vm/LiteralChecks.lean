import Midfall.Compiler.Coverage.Vm.LiteralImage

/-! All sources of a Direct fold are disjoint and read-only throughout the native weighted suffix. -/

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

open Direct (Build Layout Gates pool)
open Qvm (Stream columns)
open Vm.Execution (vkBase mainSlot resultSlot ySlot)
open PlanNew (pn)
variable {u : Build} {f : Vm.Frame}


namespace Image

theorem free_live (h : Image l B u) :
    ∀ a ∈ liveCells u B, u.layout.free a := by
  rw [liveCells,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_append]
  refine ⟨h.challenge_free,h.result_free,fun _ ha => h.input_free ha,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact h.const_free (List.mem_range.mp hi)

theorem distinct (h : Image l B u) (hb : bindings v δ l = some B) : (liveCells u B).Nodup := by
  rw [liveCells,h.challenge,h.result,List.nodup_cons,List.nodup_cons,List.nodup_append]
  have h1 := h.mem.first
  have h2 := h.mem.second
  have hy : ySlot l ∉ B.addresses := by
    intro hy
    have he := (h.mem.input _ hy).2.2.1
    unfold Separate at he
    omega
  have hd : resultSlot l ∉ B.addresses := by
    intro hd
    have he := (h.mem.input _ hd).2.2.2.1
    unfold Separate at he
    omega
  simp only [List.mem_cons,List.mem_append,List.mem_map,List.mem_range,not_or]
  refine ⟨⟨by omega,hy,?_⟩,⟨hd,?_⟩,(bindings_ok hb).2.2.2.1,?_,?_⟩
  · rintro ⟨i,hi,e⟩
    have := h.const_below hi
    omega
  · rintro ⟨i,hi,e⟩
    have := h.const_below hi
    omega
  · refine List.Nodup.map ?_ List.nodup_range
    intro i j e
    unfold Layout.constPtr at e
    omega
  · rintro a ha b ⟨i,hi,rfl⟩
    have := h.const_below hi
    have := (h.mem.input _ ha).1
    omega

theorem supported (h : Image l B u) (hb : bindings v δ l = some B) (ht : Stream v f u.gs)
    (hc : l.sortedSimple = columns v) (hs : Suitable l B O)
    (hn : u.layout.count = u.gs.length + O.terms.size) :
    Supported u B O :=
  ⟨(h.printed hb ht hc (by omega)).valid,hn,h.distinct hb,h.free_live,
    fun _ hg _ hu => h.agree hb (ht.reads _ hg _ hu),hs.coverage⟩

theorem parsed (h : Image l B u) (hb : bindings v δ l = some B) (ht : Stream v f u.gs)
    (hc : l.sortedSimple = columns v) (hs : Suitable l B O)
    (hn : u.layout.count = u.gs.length + O.terms.size)
    (he : u.families.lines = (Callback.weighted u.layout O.terms.toList).map Write.text) :
    Syntax.LiteralDirect.Certificate u (Callback.weighted u.layout O.terms.toList) :=
  (h.printed hb ht hc (by omega)).certificate
    (h.challenge.symm ▸ h.mem.batch.1) (h.result.symm ▸ h.mem.dest.1)
    h.mem.inputs hs hn he

end Image

#assert_axioms Image.free_live [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.parsed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

