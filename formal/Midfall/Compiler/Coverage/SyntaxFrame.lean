import Midfall.Compiler.Coverage.SyntaxChunks
import Midfall.Compiler.Coverage.SyntaxExit

/-! The concrete outer scopes. Account for every optional helper before the first statement. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000


open GenAst Midfall.LoweringV2
variable {p : Decider.Shell.Pin} {cs : Table} {a xs ys : Names}
  {c : Bool} {extra : Prototypes} {b : Body} {γ : Ctx}

def Optional (hs : Prototypes) : Prop := (hs.map Prod.fst).Sublist optional

def funcs (c : Bool) (extra : Prototypes) := sig c ++ extra

def frame (cs : Table) (p : Decider.Shell.Pin) (c : Bool) (extra : Prototypes) (xs : Names) : Ctx :=
  ⟨cs,funcs c extra,xs ++ Decider.Shell.locals p,[],false,false,false⟩

theorem after_frame (cs : Table) (p : Decider.Shell.Pin) (c : Bool) (extra : Prototypes)
    (xs : Names) (b : Body) :
    (frame cs p c extra xs).afterAll b = frame cs p c extra (declared b ++ xs) := by
  rw [declared_after,frame,frame,List.append_assoc]

theorem after_decls (cs : Table) (p : Decider.Shell.Pin) (c : Bool) (extra : Prototypes)
    (xs : Names) (e : declared b = ys) :
    (frame cs p c extra xs).afterAll b = frame cs p c extra (ys ++ xs) := by
  rw [after_frame,e]

theorem locals_ok (p : Decider.Shell.Pin) : Local (Decider.Shell.locals p) := by cases p <;> rfl

theorem enter_eq (hp : prototypes b = funcs c extra) (cs : Table) (p : Decider.Shell.Pin) :
    (Ctx.root cs (Decider.Shell.locals p)).enter b = frame cs p c extra [] := by
  simp only [Ctx.root,Ctx.enter,hp,List.append_nil]; rfl

theorem optional_sub (h : Optional extra) (c : Bool) :
    ((funcs c extra).map Prod.fst).Sublist ((sig true).map Prod.fst ++ optional) := by
  rw [funcs,List.map_append]
  apply List.Sublist.append _ h
  cases c <;> decide +kernel

theorem Free.sub (h : Free γ xs) (hs : ys.Sublist xs) : Free γ ys :=
  ⟨List.all_eq_true.mpr (fun _ hx => h.1.mem (hs.subset hx)),hs.nodup h.2.1,
    fun _ hx => h.2.2 _ (hs.subset hx)⟩

theorem fresh_funcs (h : Supply a cs) (p : Decider.Shell.Pin) (c : Bool) (he : Optional extra) :
    (Ctx.root cs (Decider.Shell.locals p)).Fresh ((funcs c extra).map Prod.fst) := by
  apply (bridge_root h (locals_ok p)).fresh
  apply Free.sub _ (optional_sub he c)
  cases p <;> simp only [Decider.Shell.locals] <;> decide +kernel

theorem fun_lookup {f : String} {k : Signature} {fs : Prototypes}
    (h : fs.lookup f = some k) (xs : Prototypes) : (fs ++ xs).lookup f = some k := by
  rw [List.lookup_append,h]
  rfl

theorem bridge_start (h : Supply a cs) (he : Optional extra) (p : Decider.Shell.Pin) (c : Bool) :
    Bridge a (start c) (frame cs p c extra []) := by
  refine ⟨h,locals_ok p,?_,?_,fun _ _ hf => fun_lookup hf _,rfl,rfl,rfl⟩
  · change ["vk"] ⊆ Decider.Shell.locals p
    cases p <;> simp [Decider.Shell.locals]
  · intro x hx
    have ho : x ∈ extra.map Prod.fst → x ∈ optional := fun hz => he.subset hz
    have hn := h.disjoint x hx
    cases p <;> simp only [frame,funcs,start,Ctx.used,Decider.Shell.locals,List.map_nil,
      List.map_append,List.nil_append,List.append_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil] <;> tauto

theorem guard (c : Bool) : seq 63 common (start c) mainGuardBlock = true :=
  by cases c <;> decide +kernel

theorem init (c : Bool) : seq 63 common (start c) mainLocals = true :=
  by cases c <;> decide +kernel

theorem exit (c : Bool) : seq 63 common main
    (emitFinalPairingArms c 4096 ++ emitTraceReturnBlock) = true := by
  cases c with
  | false => decide +kernel
  | true =>
    simp only [emitFinalPairingArms,emitAccBatch,Exit.domain_tag,ite_true]
    decide +kernel

#assert_axioms fresh_funcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms bridge_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms init [propext, Classical.choice, Quot.sound] native []
#assert_axioms exit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
