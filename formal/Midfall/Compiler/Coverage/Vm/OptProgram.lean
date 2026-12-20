import Midfall.Compiler.Coverage.Vm.OptWeave

/-! The compact action sequence lowers in order. Later helper requests preserve every earlier derivation. -/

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

open Qvm (nodes)

open CompactDirect (ordered)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

open CompactDirect (Piece pieces collect candidates Pattern Catalog Action actions)
variable {us vs ws : List Piece} {cat : Catalog} {pat : Pattern}

variable {as : List Action} {act : Action} {st' st₁ st₂ : Stats}

open CompactDirect (Lower)

def atDepth (b : Build) (opts : Options) (cat : Catalog) (n : Nat) : Action → Lower Expr
  | .matrix m => CompactDirect.weave b cat m
  | .dot p => CompactDirect.dot b p
  | .scalar z => CompactDirect.lower b opts cat n z

def Lowered (b : Build) (opts : Options) (cat : Catalog) (n : Nat) : Prop :=
  ∀ {z st st' e}, genuine b z →
    (CompactDirect.lower b opts cat n z).run st = some (e,st') →
    st.powers ≤ st'.powers ∧ st.dots ≤ st'.dots ∧
    Derives b true st' (nodes z) e (value b z)

theorem Prepared.action (h : Prepared b cat) (ih : Lowered b opts cat n)
    (hg : proper b act) (hr : (atDepth b opts cat n act).run st = some (e,st')) :
    st.powers ≤ st'.powers ∧ st.dots ≤ st'.dots ∧
    Derives b true st' (charge act - 1) e (target b act) := by
  cases act with
  | scalar z => exact ih (z := z) hg hr
  | matrix m =>
    obtain ⟨hp,hd,he⟩ := h.weave (m := m) hg hr
    exact ⟨hp,hd,he.mono (Nat.zero_le _)⟩
  | dot p =>
    obtain ⟨hp,hd,he⟩ := PatternOk.dot (pat := p) hg hr
    exact ⟨hp,hd,he.mono (Nat.zero_le _)⟩

theorem Prepared.map (h : Prepared b cat) (ih : Lowered b opts cat n)
    (hg : ∀ a ∈ as, proper b a)
    (hr : (as.mapM (atDepth b opts cat n)).run st = some (es,st')) :
    st.powers ≤ st'.powers ∧ st.dots ≤ st'.dots ∧ Trees b st' as es := by
  induction as generalizing st es with
  | nil =>
    rw [List.mapM_nil] at hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    exact ⟨le_rfl,le_rfl,.nil⟩
  | cons a as hx =>
    rw [List.mapM_cons] at hr
    obtain ⟨x,mid,h₁,hr⟩ := bindRun hr
    obtain ⟨ys,last,h₂,hr⟩ := bindRun hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    obtain ⟨hp,hd,he⟩ := h.action ih (hg _ List.mem_cons_self) h₁
    obtain ⟨hu,hv,ht⟩ := hx (fun _ ha => hg _ (List.mem_cons_of_mem _ ha)) h₂
    exact ⟨hp.trans hu,hd.trans hv,.cons (he.extend hu hv) ht⟩

def combine : List Expr → Expr
  | [] => num 0
  | x :: es => es.foldl Emit.plus x

theorem Trees.combine (h : Trees b st as es) (hn : (as.map charge).sum ≤ d+1) :
    Derives b true st d (combine es) (as.map (target b)).sum := by
  cases h with
  | nil =>
    have hh := Derives.lit (b := b) (k := true) (st := st) 0
    rw [Formal.scalar_zero,ZMod.val_zero] at hh
    exact hh.mono (Nat.zero_le _)
  | @cons act x as es hd ht =>
    rw [List.map_cons,List.sum_cons] at hn
    rw [List.map_cons,List.sum_cons]
    have := charge_pos act
    exact (ht.fold hd).mono (by omega)

theorem Prepared.sum (h : Prepared b cat) (ho : options opts) (ih : Lowered b opts cat n)
    (hz : genuine b z) (ha : CompactDirect.actions cat (pieces b opts z).length (pieces b opts z) = some as)
    (hr : (as.mapM (atDepth b opts cat n)).run st = some (es,st')) :
    st.powers ≤ st'.powers ∧ st.dots ≤ st'.dots ∧
    Derives b true st' (nodes z) (combine es) (value b z) := by
  obtain ⟨hc,hm,he⟩ := pieces_ok ho hz
  obtain ⟨hg,hs,hq⟩ := h.actions hc ha
  obtain ⟨hp,hd,ht⟩ := h.map ih hg hr
  exact ⟨hp,hd,(ht.combine (hs.trans hm)).change (hq.trans he)⟩

#assert_axioms Prepared.action [propext, Classical.choice, Quot.sound] native []
#assert_axioms Prepared.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Trees.combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms Prepared.sum [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
