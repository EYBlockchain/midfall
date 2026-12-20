import Midfall.Compiler.Coverage.Flow.PcsSimMsmLimbs

/-! Each selector stages the specified fixed commitment with its indexed accumulated word. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Fused

noncomputable section

open Opening (x3At x4At fullPower powTerm qAt weights qTerms dot vTerm Row Point unitPoint scaled)
open Interpolation (unit_left unit_right)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β γ : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}

open PcsCode (Cursor finalPass)
variable {v₂ : Vm.Execution.Value} {from_ mid to_ : Cursor}
    {A B C : State → Prop} {col : EcPoint} {dst : Nat}

variable {env : Setup}

open Opening (byPower)
variable {rj ri : Nat}
def selectorStep (l : Vm.Plan) (k : Nat) :=
  PcsCode.selected l.data (finalPass l.memory) (query k)

def selectorLoad (i : Nat) :=
  yop Op.mload [yop Op.add [yvar "SELECTOR_ACC_MPTR",ylit (i*wordBytes)]]

theorem selected_pair (h : Assets env) (hs : Selector env j i) :
    let a := coefficient rj ri
    Course env from_ (selectorStep env.l k from_ (j,i))
      (expected rj ri [Opening.selector env.l i]) (Held k a) (Held k a) := by
  intro a
  refine ⟨Nat.le_succ _,?_⟩
  intro s X hn hp hq
  have ha := hs.point.use hp.writes
  let t := s.copy (env.pair from_.1) (unitPoint (fixed env.l i))
  have hb : InputWord t.heap (sel env.l j) := hs.word.use (hp.partialWrite hn)
  have he : Read env.ctx 0 s (slot env.cs 63
      (ptrExpr (env.l.data.fixedComms.getD i g1Identity).base)) (.known (fixed env.l i)) := by
    rw [hs.ptr]
    exact Read.number (by decide) _
  have hx : Scalar env.ctx 1 t (slot env.cs 62 (yvar (query k))) a := by
    obtain ⟨v,hv,hc⟩ := hq
    exact ⟨_,Read.named (by decide) (by decide) h.refs.supply query_stem hv,hc⟩
  have hy : Read env.ctx 1 t (slot env.cs 62 (selectorLoad j))
      (.field (Opening.wordAt (sel env.l j))) :=
    Read.wordAt (D := 60) (by decide) (by decide) h.refs.selector (i := j) hb.1 hb.2
  have hf := Read.product (s := t) (d := 0) (D := 62) (by decide) (by decide)
    h.refs.supply hp.regs.modulus hx hy.scalar
  have hr := write_pair (Setup.safe h.safe hn) ha.1 ha.2 he hf
  have hc : samePoint (scaled (times a (Opening.wordAt (sel env.l j))) (unitPoint (fixed env.l i)))
      (expected rj ri [Opening.selector env.l i]) = true := by
    rw [Opening.selector,hs.address]
    exact compare_product (.load _)
  exact ⟨_,_,rfl,hr,hp.pair hn rfl hc,hq⟩

theorem selectors (h : Assets env) {xs : List (Nat × Nat)}
    (hx : xs ⊆ enumIdx env.l.meta_.simpleSelectorCols) :
    Course env from_ (xs.foldl (selectorStep env.l k) from_)
      (expected rj ri ((xs.map Prod.snd).map (Opening.selector env.l)))
      (Held k (coefficient rj ri)) (Held k (coefficient rj ri)) := by
  induction xs generalizing from_ with
  | nil => exact Course.empty
  | cons p xs ih =>
    obtain ⟨j,i⟩ := p
    have hs := selected_pair (k := k) (ri := ri) (rj := rj) (from_ := from_) h
      (h.selectors (j,i) (hx List.mem_cons_self))
    have ht := hs.append (ih (fun _ hu => hx (List.mem_cons_of_mem _ hu)))
    rw [← expected_append] at ht
    exact ht

#assert_axioms selected_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectors [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
