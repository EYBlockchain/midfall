import Midfall.Compiler.Coverage.Vm.OptLower

/-! A whole generated set of gate functions carries a derivation for each gate in the exact native order. -/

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

open Direct (Identity Gates)
open Qvm (weightRows)

variable {rows : Gates} {row : Identity FrR} {st' : Stats}

inductive Aligned (b : Build) (k : Bool) (st : Stats) : Gates → List Expr → Prop where
  | nil : Aligned b k st [] []
  | cons {r : Identity FrR} {rs : Gates} {e : Expr} {es : List Expr} :
      Derives b k st (nodes r.2) e (value b r.2) → Aligned b k st rs es →
      Aligned b k st (r :: rs) (e :: es)

theorem Aligned.length (h : Aligned b k st rows es) : es.length = rows.length := by
  induction h <;> simp_all

theorem Aligned.shape (h : Aligned b k st rows es) (hp : Writes.Printed b.layout b.gs)
    (hn : weightRows rows ≤ 32768) : ∀ x ∈ es, E b k st 32768 x := by
  induction h with
  | nil => simp
  | @cons r rs e es hc _ ih =>
    have hm : nodes r.2 + weightRows rs ≤ 32768 := hn
    simp only [List.forall_mem_cons]
    exact ⟨(hc.shape hp).mono (by omega),ih (by omega)⟩

def Realized (b : Build) (fs : Block) (g : Generated) : Prop :=
  ∃ k es, g.body = body b fs k g.stats es ∧ Aligned b k g.stats b.gs es

theorem Realized.shape (h : Realized b fs g) (ho : OptimizerInput b fs) : Shape b fs g := by
  obtain ⟨k,es,he,ha⟩ := h
  exact ⟨k,es,he,ha.length,ha.shape ho.addresses ho.mass⟩

def numbered (b : Build) (k : Bool) (rows : Gates) (es : List Expr) (i : Nat) : Block :=
  ((rows.zip es).zipIdx i).map fun ((row,x),j) => gate b k row.1 x j

theorem numbered_cons : numbered b k (row :: rows) (e :: es) i =
    gate b k row.1 e i :: numbered b k rows es (i+1) := by
  rw [numbered,List.zip_cons_cons,List.zipIdx_cons,List.map_cons]
  rfl

variable {σ : Type} {fn : Identity FrR × Nat → StateT σ Option Stmt}
  {I : σ → Prop} {stats : σ → Stats} {s₀ s₁ : σ} {ds : Block}

def Step (b : Build) (k : Bool) (fn : Identity FrR × Nat → StateT σ Option Stmt)
    (I : σ → Prop) (stats : σ → Stats) : Prop :=
  ∀ {s₀ s₁ : σ} {r : Identity FrR} {i : Nat} {d : Stmt}, I s₀ → r ∈ b.gs →
    (fn (r,i)).run s₀ = some (d,s₁) → I s₁ ∧
    (stats s₀).powers ≤ (stats s₁).powers ∧ (stats s₀).dots ≤ (stats s₁).dots ∧
    ∃ x, d = gate b k r.1 x i ∧ Derives b k (stats s₁) (nodes r.2) x (value b r.2)

theorem Step.all (h : Step b k fn I stats) (h₀ : I s₀)
    (hs : ∀ r ∈ rows, r ∈ b.gs)
    (hr : ((rows.zipIdx i).mapM fn).run s₀ = some (ds,s₁)) :
    I s₁ ∧ (stats s₀).powers ≤ (stats s₁).powers ∧ (stats s₀).dots ≤ (stats s₁).dots ∧
    ∃ es, ds = numbered b k rows es i ∧ Aligned b k (stats s₁) rows es := by
  induction rows generalizing s₀ i ds with
  | nil =>
    rw [List.zipIdx_nil,List.mapM_nil] at hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    exact ⟨h₀,le_rfl,le_rfl,[],rfl,.nil⟩
  | cons r rs ih =>
    rw [List.zipIdx_cons,List.mapM_cons] at hr
    obtain ⟨d,mid,h₁,hr⟩ := bindRun hr
    obtain ⟨tail,last,h₂,hr⟩ := bindRun hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    obtain ⟨hm,hp,hd,x,rfl,he⟩ := h h₀ (hs _ List.mem_cons_self) h₁
    obtain ⟨hl,hu,hv,es,rfl,ha⟩ := ih hm (fun r hr => hs r (List.mem_cons_of_mem _ hr)) h₂
    exact ⟨hl,hp.trans hu,hd.trans hv,x :: es,numbered_cons.symm,.cons (he.extend hu hv) ha⟩

#assert_axioms Aligned.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Aligned.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Realized.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms numbered_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Step.all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
