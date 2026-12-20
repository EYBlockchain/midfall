import Midfall.Compiler.Permissions.Eval

/-! Function environments are unchanged by restricting builtin effects. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


/-- Re-index a declaration with a machine that uses the very same
syntax, words, states and literals and a different builtin relation. -/
abbrev Oracle := Op → List U256 → EvmState → BuiltinResult U256 EvmState → Prop

@[reducible] def machine (impl : Oracle) : YulSemantics.Dialect :=
  { evm with Builtin := impl }

variable (impl : Oracle)

def decl (d : FDecl evm) : FDecl (machine impl) := ⟨d.params,d.rets,d.body⟩

def scope (s : YulSemantics.FScope evm) : YulSemantics.FScope (machine impl) :=
  s.map (fun p => (p.1,decl impl p.2))

def liftF (fs : Funs) : FunEnv (machine impl) := fs.map (scope impl)

theorem lift_hoist (b : Block Op) :
    scope impl (YulSemantics.hoist evm b) = YulSemantics.hoist (machine impl) b := by
  induction b with
  | nil => rfl
  | cons st ss ih =>
    cases st <;> simp only [YulSemantics.hoist,List.filterMap_cons] <;> try exact ih
    change (_,_) :: scope impl (YulSemantics.hoist evm ss) =
      (_,_) :: YulSemantics.hoist (machine impl) ss
    rw [ih]
    rfl

theorem lift_block (b : Block Op) (fs : Funs) :
    liftF impl (YulSemantics.hoist evm b :: fs) =
      YulSemantics.hoist (machine impl) b :: liftF impl fs := by
  rw [liftF,List.map_cons,lift_hoist]
  rfl

theorem lift_lookup (fs : Funs) (x : Ident) :
    YulSemantics.lookupFun (liftF impl fs) x =
    (YulSemantics.lookupFun fs x).map (fun p => (decl impl p.1,liftF impl p.2)) := by
  induction fs with
  | nil => rfl
  | cons s fs ih =>
    have e : (scope impl s).find? (fun p => p.1 = x) =
        (s.find? fun p => p.1 = x).map (fun p => (p.1,decl impl p.2)) := by
      rw [scope,List.find?_map]; rfl
    change YulSemantics.lookupFun (scope impl s :: liftF impl fs) x = _
    rw [YulSemantics.lookupFun,YulSemantics.lookupFun,e]
    cases s.find? (fun p => p.1 = x) with
    | none => exact ih
    | some pair => rfl

variable {impl} {fs : Funs} {d : FDecl (machine impl)} {env : FunEnv (machine impl)} {x : Ident}

theorem resolve (h : YulSemantics.lookupFun (liftF impl fs) x = some (d,env)) :
    ∃ fd tail, YulSemantics.lookupFun fs x = some (fd,tail) ∧
      d = decl impl fd ∧ env = liftF impl tail := by
  rw [lift_lookup] at h
  obtain ⟨⟨f,t⟩,he,hft⟩ := Option.map_eq_some_iff.mp h
  cases hft
  exact ⟨_,_,he,rfl,rfl⟩

theorem found {fd : FDecl evm} {tail : Funs}
    (h : YulSemantics.lookupFun fs x = some (fd,tail)) :
    YulSemantics.lookupFun (liftF impl fs) x = some (decl impl fd,liftF impl tail) := by
  rw [lift_lookup,h]
  rfl


#assert_axioms lift_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms lift_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms found [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
