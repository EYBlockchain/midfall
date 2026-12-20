import Midfall.Compiler.Coverage.SyntaxLoops
import Midfall.Compiler.Coverage.SyntaxProof
import Midfall.Compiler.Coverage.SyntaxCommon

/-! Compose all PCS regions under the lexical wrapper emitted by emitPcsFromPlan. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open YulSemantics (Stmt hoist)
variable {bs : List Body}

theorem pcs_hoist (bs : List Body) : hoist evm (bs.map Stmt.block) = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem pcs_list (env : External key fs)
    (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) (hb : ∀ b ∈ bs, Pcs b) :
    Runs key boundary fs xs h (bs.map Stmt.block) (Same xs)
      (34000 + count 63 (bs.map Stmt.block)) := by
  induction bs generalizing xs h with
  | nil => exact (Runs.nil (post := Same xs) (h := h) (xs := xs) rfl).cost (by omega)
  | cons b bs ih =>
    rw [List.map_cons,show 63 = 62+1 from rfl,Budget.cons,Budget.inside]
    let d := 34000 + (count 62 b + count 63 (bs.map Stmt.block))
    have he : Exec key boundary fs xs h (.block b) (Same xs) d :=
      fun n hn => hb b List.mem_cons_self env hs hr h n (by dsimp [d] at hn; omega)
    rw [show 34000 + (1 + count 62 b + count (62+1) (bs.map Stmt.block)) = d+1 by
      dsimp [d]; omega]
    apply he.cons
    intro ys k hy
    unfold Same at hy
    have ht := ih (h := k) (xs := ys) (by rw [hy]; exact hs) (by rw [hy]; exact hr)
      (fun c hc => hb c (List.mem_cons_of_mem b hc))
    exact ht.weaken (fun _ _ hw => Eq.trans hw hy) (by dsimp [d]; omega)

theorem pcs (env : External key fs)
    (hs : "success" ∈ keys xs) (hr : "r" ∈ keys xs) (hb : ∀ b ∈ bs, Pcs b) :
    Runs key boundary fs xs h [.block (bs.map Stmt.block)] (Same xs)
      (34001 + count 64 [.block (bs.map Stmt.block)]) := by
  have hp := pcs_list (h := h) env.push hs hr hb
  have hz : hoist evm (bs.map Stmt.block) = [] := pcs_hoist _
  rw [show 64 = 63+1 from rfl,Budget.block]
  have ha : Exec key boundary fs xs h (.block (bs.map Stmt.block)) (Same xs)
      (34000 + count 63 (bs.map Stmt.block) + 1) := by
    apply block (zs := [])
    rw [hz]
    exact hp
  exact (ha.one (by omega)).cost (by omega)

#assert_axioms pcs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access

namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Scope Source
open YulSemantics (Stmt)
variable {bs : List Body}

theorem pcs_functions (bs : List Body) : prototypes (bs.map Stmt.block) = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem pcs_list (hb : ∀ b ∈ bs, region 62 common main b = true) :
    seq 62 common main (bs.map Stmt.block) = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [seq,List.map_cons,spine,Bool.and_eq_true]
    exact ⟨hb b List.mem_cons_self,ih (fun x h => hb x (List.mem_cons_of_mem b h))⟩

theorem pcs (hb : ∀ b ∈ bs, region 62 common main b = true) :
    seq 63 common main [.block (bs.map Stmt.block)] = true := by
  rw [seq,spine,Bool.and_eq_true]
  refine ⟨?_,rfl⟩
  rw [line,show 63 = 62+1 by rfl,region_eq]
  simp only [Ctx.enter,pcs_functions,List.nil_append]
  exact ⟨by decide +kernel,pcs_list hb⟩

#assert_axioms pcs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
