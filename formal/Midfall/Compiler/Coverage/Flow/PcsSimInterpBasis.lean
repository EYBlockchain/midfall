import Midfall.Compiler.Coverage.Flow.PcsSimInterpPeers
import Midfall.Compiler.Coverage.Flow.PcsSimInterpFactor

/-! Construct all basis products without changing their order or association. -/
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


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}

open PcsCode (factor)
open Pcs.Render (others)

theorem factor_all (ha : Supply Typing.common cs) (h : Active l rs v s)
    (hj : r₀' ∈ rs) (hp : ps ⊆ rs) (hne : ps ≠ []) (hw : w.value.canonical = some a₀) :
    Raw cs ctx 61 2000 (s.push (label j) w)
      (ps.map (fun k => factor j (rotRef rs r₀') (rotRef rs k)))
      (s.push (label j) (.field ((factors l r₀' ps).foldl times a₀))) := by
  induction ps generalizing w a₀ with
  | nil => contradiction
  | cons k ks ih =>
    have hu := factor_one (ctx := ctx) (j := j) ha h hj (hp List.mem_cons_self) hw
    rw [List.map_cons,factors,List.map_cons,List.foldl_cons]
    by_cases hk : ks = []
    · subst ks; exact hu
    exact hu.cons (ih (fun _ hx => hp (List.mem_cons_of_mem _ hx)) hk (field_canonical _))

theorem positive (l : Vm.Plan) (j : Nat) (hj : j < ps.length) (h : 1 < ps.length) :
    others ps j ≠ [] := by
  have ht := Opening.peers_length (ps := (make l j ps []).points) (.lit 0)
    (j := j) (by rw [size]; exact hj)
  rw [basis_peers,List.length_map,size] at ht
  intro he
  rw [he,List.length_nil] at ht
  omega

theorem basis_one (ha : Supply Typing.common cs) (h : Active l rs v s)
    (hp : ps ⊆ rs) (hn : 1 < ps.length) (hr : ps[j]? = some r₀') :
    Raw cs ctx 61 2000 s (PcsCode.basis rs ps (j,r₀'))
      (s.push (label j) (.field (product (factors l r₀' (others ps j))))) := by
  have ho : others ps j ⊆ rs := fun _ hx => hp (PcsText.others_mem hx)
  have he := positive (l := l) j (List.getElem?_eq_some_iff.mp hr).choose hn
  exact (Raw.init (v := .known 1) (by decide)
    (Read.number (by decide) _)).append (factor_all (j := j) ha h
      (hp (List.mem_of_getElem? hr)) ho he one_canonical)

theorem basis_all (ha : Supply Typing.common cs) (h : Active l rs v s)
    (hp : ps ⊆ rs) (hn : 1 < ps.length) :
    Raw cs ctx 61 2000 s ((enumIdx ps).map (PcsCode.basis rs ps)).flatten
      (extend s (fields "lbasis_" (bases l ps))) := by
  rw [←bank_full,bases_size,←List.flatMap_def]
  apply Raw.enumDrop (bank s "lbasis_" (bases l ps)) (by decide) ps (Nat.zero_le _)
  intro j _ r hr
  rw [bank_succ (bases_at hr)]
  have ht : Active l rs v (bank s "lbasis_" (bases l ps) j) :=
    h.more (.fields lb (by decide))
  exact basis_one ha ht hp hn hr

#assert_axioms factor_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms basis_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms basis_all [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
