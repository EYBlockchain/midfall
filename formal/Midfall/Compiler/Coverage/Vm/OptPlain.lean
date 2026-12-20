import Midfall.Compiler.Coverage.Vm.OptDerive

/-! Every recursively emitted arithmetic statement has a derivation no deeper than its gate. Additional helpers do not change existing derivations. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

theorem InputCell.existing (h : InputCell b p a) : Existing b p := by
  cases h with
  | slot h =>
    obtain ⟨r,hr,hl⟩ := h
    exact .inl ⟨r,hr,_,hl,rfl⟩
  | fixed h => exact .inr (.inl ⟨_,List.idxOf_lt_length_of_mem h,rfl⟩)

theorem View.existing {as : List Coeff} (h : View b p as) (hi : i < as.length) :
    Existing b (p+32*i) := (h i _ (List.getElem?_eq_getElem hi)).existing

theorem high {l : Vm.Plan} {B : Bindings} {O : Output}
    (hi : Writes.Image l B b) (hs : Direct.Structured.Supported b B O)
    (hv : 4096 ≤ Vm.Execution.vkBase l) : High b := by
  rintro p (⟨g,hg,u,hu,rfl⟩|⟨i,_,rfl⟩|⟨i,hi',rfl⟩)
  · have hh := (hi.mem.input _ (hs.2.2.2.2.1 g hg u hu).1).1
    omega
  · obtain ⟨off,hc,_⟩ := hi.key
    rw [Layout.constPtr,hc]
    omega
  · rw [hi.scratch] at hi'
    omega

theorem Derives.shape (h : Derives b k st d x a)
    (hp : Writes.Printed b.layout b.gs) : E b k st d x := by
  induction h with
  | lit v => exact .lit (v.val_lt.trans (by decide))
  | read h => exact .read (h.word hp) h.existing
  | plus _ _ hx hy => exact .plus hx hy
  | mul _ _ hx hy => exact .mul hx hy
  | neg _ hx => exact .neg hx
  | sub _ hx => exact .sub hx
  | power hs _ hx => exact .power hs hx
  | dot hs h₁ h₂ e₁ e₂ hz hn =>
    exact .dot hs (h₁.base hp (by omega)) (h₂.base hp (by omega)) hz hn
      (fun _ hi => ⟨h₁.word hp (by omega),h₂.word hp (by omega)⟩)
      fun _ hi => ⟨h₁.existing (by omega),h₂.existing (by omega)⟩
  | conv hk h₀ h₁ h₂ e₀ e₁ e₂ hz hn =>
    exact .conv hk (h₀.base hp (by omega)) (h₁.base hp (by omega)) (h₂.base hp (by omega)) hz hn
      (fun _ _ hi hj => ⟨h₀.word hp (by omega),h₁.word hp (by omega),h₂.word hp (by omega)⟩)
      fun _ _ hi hj => ⟨h₀.existing (by omega),h₁.existing (by omega),h₂.existing (by omega)⟩
  | mono _ hd hx => exact .mono hx hd

theorem Derives.extend (h : Derives b k st d x a) {st' : Stats}
    (hp : st.powers ≤ st'.powers) (hd : st.dots ≤ st'.dots) :
    Derives b k st' d x a := by
  induction h with
  | lit v => exact .lit v
  | read h => exact .read h
  | plus _ _ hx hy => exact .plus hx hy
  | mul _ _ hx hy => exact .mul hx hy
  | neg _ hx => exact .neg hx
  | sub _ hx => exact .sub hx
  | power hs _ hx => exact .power (hs.trans_le hp) hx
  | dot hs h₁ h₂ e₁ e₂ hz hn => exact .dot (hs.trans_le hd) h₁ h₂ e₁ e₂ hz hn
  | conv hk h₀ h₁ h₂ e₀ e₁ e₂ hz hn => exact .conv hk h₀ h₁ h₂ e₀ e₁ e₂ hz hn
  | mono _ hn hx => exact .mono hx hn

theorem Derives.change (h : Derives b k st d x a) (he : a = a') :
    Derives b k st d x a' := he ▸ h

open Qvm (nodes)

theorem nodes_pos (z : Formula) : 0 < nodes z := by cases z <;> simp [nodes]

theorem plain (hz : genuine b z) :
    Derives b k st (nodes z) (Emit.plain b z) (value b z) := by
  induction z with
  | constant v =>
    rw [Emit.plain]
    cases he : Emit.location b (.constant v) with
    | none => exact (Derives.lit v).mono (Nat.zero_le _)
    | some p => exact (Derives.read (inputCell hz he)).mono (Nat.zero_le _)
  | simpleSelector j =>
    have h := Derives.lit (b := b) (k := k) (st := st) 1
    rw [Formal.scalar_one,ZMod.val_one] at h
    exact h.mono (Nat.zero_le _)
  | slot l => exact (Derives.read (.slot (hz l List.mem_cons_self))).mono (Nat.zero_le _)
  | negated z ih =>
    rw [Emit.plain,value,nodes,Nat.add_comm]
    exact .neg (ih hz)
  | sum x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.sum.mp hz
    rw [Emit.plain,value,nodes,add_assoc,Nat.add_comm 1]
    exact .plus ((hx h₁).mono (by omega)) ((hy h₂).mono (by omega))
  | product x y hx hy =>
    obtain ⟨h₁,h₂⟩ := genuine.product.mp hz
    rw [Emit.plain,value,nodes,add_assoc,Nat.add_comm 1]
    exact .mul ((hx h₁).mono (by omega)) ((hy h₂).mono (by omega))

#assert_axioms InputCell.existing [propext, Classical.choice, Quot.sound] native []
#assert_axioms View.existing [propext, Classical.choice, Quot.sound] native []
#assert_axioms high [propext, Classical.choice, Quot.sound] native []
#assert_axioms Derives.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Derives.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Derives.change [propext, Classical.choice, Quot.sound] native []
#assert_axioms nodes_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms plain [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
