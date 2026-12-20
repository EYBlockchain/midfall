import Midfall.Compiler.Coverage.Vm.OptCompactLower
import Midfall.Compiler.Coverage.Vm.OptArguments
import Midfall.Compiler.Coverage.Vm.OptOrdinary

/-! The actual translation selects a proved ordinary or compact body for all advertised optimization options. This includes the positive convolution guard and its fallback. -/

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

theorem compact_step (h : Prepared b cat) (ho : options opts) :
    Step b true (fun (r,i) => CompactDirect.gate b opts cat r i) (fun _ => True) id := by
  intro s t r i d _ hg hr
  change (CompactDirect.gate b opts cat r i).run s = some (d,t) at hr
  unfold CompactDirect.gate at hr
  obtain ⟨x,u,hx,hr⟩ := bindRun hr
  obtain ⟨rfl,rfl⟩ := pureRun hr
  obtain ⟨hp,hd,he⟩ := h.lower ho _ (z := r.2) (fun _ hl => ⟨r,hg,hl⟩) hx
  exact ⟨trivial,hp,hd,x,rfl,he⟩

theorem compact (hi : OptimizerInput b fs) (h0 : b.layout.stackWords = 0)
    (ho : options opts) {g : CompactDirect.Generated}
    (hr : CompactDirect.generate b opts (Emit.argumentDecl b fs) = some g)
    (hn : 0 < g.convolutions) :
    Realized b fs ⟨g.body,g.stats⟩ := by
  unfold CompactDirect.generate at hr
  obtain ⟨cat,hc,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨defs,t⟩,hd,hg⟩ := Option.bind_eq_some_iff.mp hr
  obtain rfl := Option.some.inj hg
  have hh := prepared h0 ho hc
  obtain ⟨_,_,_,es,rfl,ha⟩ :=
    Step.all (compact_step hh ho) trivial (rows := b.gs) (i := 0)
      (fun r hr => hr) hd
  refine ⟨true,es,?_,ha⟩
  change 0 < cat.count at hn
  dsimp only
  rw [arguments_compact hi,hh.ready.clean,List.append_nil,ite_eq_left hn]
  rfl

theorem choice {a c : Option Generated} (h : (a <|> c) = some g) :
    a = some g ∨ c = some g := by
  cases a
  · exact .inr h
  · exact .inl h

theorem realized (hi : OptimizerInput b fs) (h0 : b.layout.stackWords = 0)
    (ho : options opts) (hr : Emit.translate b cs fs opts = some g) :
    Realized b fs g := by
  unfold Emit.translate at hr
  rw [arguments_closed hi] at hr
  dsimp only at hr
  split at hr
  · rcases choice hr with hr|hr
    · obtain ⟨cand,hc,hr⟩ := Option.bind_eq_some_iff.mp hr
      unfold guard at hr
      split at hr
      · rename_i hn
        obtain rfl := Option.some.inj hr
        exact compact hi h0 ho hc hn
      · contradiction
    · exact ordinary h0 ho hr
  · exact ordinary h0 ho hr

theorem shape (hi : OptimizerInput b fs) (h0 : b.layout.stackWords = 0)
    (ho : options opts) (hr : Emit.translate b cs fs opts = some g) :
    Shape b fs g := (realized hi h0 ho hr).shape hi

#assert_axioms compact_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms choice [propext, Classical.choice, Quot.sound] native []
#assert_axioms realized [propext, Classical.choice, Quot.sound] native []
#assert_axioms shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
