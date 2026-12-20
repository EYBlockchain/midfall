import Midfall.Compiler.Backend.ParseCompound

/-!
A checked inline assembly region survives exact token reconstruction,
including raw statement lists, block suffixes, and the lexical filter in
the Solidity shell. These theorems apply to arbitrary generated sizes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Parse

open Midfall Midfall.Lowering YulParse Scope Scope.Grammar
open YulSemantics (Expr Stmt Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table)


private theorem caseList {cs : Cases} {d : Option Body}
    (hl : ∀ p ∈ cs, LiteralOK p.1) (hc : ∀ p ∈ cs, Statements p.2)
    (hd : Statements (d.getD [])) : CasesOK cs d := by
  induction cs with
  | nil => exact .empty hd
  | cons p cs ih =>
    obtain ⟨l,a⟩ := p
    exact .cons (hl _ List.mem_cons_self) (hc _ List.mem_cons_self)
      (ih (fun _ hp => hl _ (List.mem_cons_of_mem _ hp))
        (fun _ hp => hc _ (List.mem_cons_of_mem _ hp)))

theorem round_trip {γ : Ctx} {a b : Body} (r : Region γ a b) :
    Bound γ → Statements a := by
  induction r using Region.rec (motive_1 := fun γ s _ _ => Bound γ → StmtOK s)
      (motive_2 := fun γ a _ _ => Bound γ → Statements a) with
  | block _ ih h => exact .block (ih h)
  | «function» _ found fresh _ ih h =>
    exact .function (h.funcs _ (lookup found))
      (list_ok (fun x hx => name_of_safe (fresh.2 x (List.mem_append_left _ hx)).1))
      (list_ok (fun x hx => name_of_safe (fresh.2 x (List.mem_append_right _ hx)).1))
      (ih (h.fn fresh))
  | zero ne fresh _ =>
    exact .zero (list_ok (fun x hx => name_of_safe (fresh.2 x hx).1)) ne
  | init ne fresh expr h =>
    exact .init (list_ok (fun x hx => name_of_safe (fresh.2 x hx).1)) ne (read h expr)
  | assign targets expr h =>
    exact .assign (list_ok (fun x hx => h.mem x (targets.2.2 x hx).1)) targets.1 (read h expr)
  | cond expr _ ih h =>
    exact .cond (read h expr) (ih h)
  | «switch» expr labels sz _ _ _ _ arms alt h =>
    exact .switch (read h expr) (caseList labels.2.2
      (unpair sz (fun p hp => arms p hp h)) (alt h))
  | «loop» _ start test _ _ hi hp ha h =>
    have hm := h.afterAll start
    exact .loop (hi (h.loop _ _)) (read hm test) (hp (hm.loop _ _)) (ha (hm.loop _ _))
  | effect r h => exact .effect h r
  | exit _ _ => exact .break
  | «next» _ _ => exact .continue
  | «leave» _ _ => exact .leave
  | nil _ => exact .empty
  | cons line _ hs ha h =>
    exact .cons (hs h) (ha (h.after line))
  | _ =>
    rename_i fresh _ ih
    intro h
    exact ih (h.enter fresh)


theorem Statements.parseTokens {a : Body} (ha : Statements a) :
    YulParse.parseTokens (braces (body a)) = some a := by
  have h := ha.block [] _ (le_refl _)
  rw [List.append_nil] at h
  rw [YulParse.parseTokens,h]

theorem Statements.readBlock {a : Body} (ha : Statements a) (rest : Toks) :
    Source.readBlock (braces (body a) ++ rest) = some (a,rest) := by
  have length : (braces (body a)).length + 1 ≤ (braces (body a) ++ rest).length + 1 := by
    rw [List.length_append]; omega
  have take : ((braces (body a) ++ rest).take
      ((braces (body a) ++ rest).length - rest.length)) = braces (body a) := by
    simp
  rw [Source.readBlock,ha.block rest _ length]
  simp only [Option.bind_eq_bind,Option.bind_some,take]
  have h := braces_clean ha.clean
  change (braces (body a)).all GoodToken = true at h
  delta GoodToken at h
  rw [h]
  rfl

theorem inline_region {cs : Table} {vars : Names} {a b : Body}
    (hc : Constants cs) (hv : vars = [] ∨ vars = ["vk"] ∨ vars = ["quotientEvaluator","vk"])
    (hr : Region (.root cs vars) a b) : Statements a :=
  round_trip hr (.root hc hv)

#assert_axioms round_trip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Statements.parseTokens [propext, Classical.choice, Quot.sound] native []
#assert_axioms Statements.readBlock [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Parse
