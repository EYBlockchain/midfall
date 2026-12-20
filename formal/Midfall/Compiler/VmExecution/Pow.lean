import Midfall.Compiler.VmExecution.Builtins

/-!
`q_pow5` is an ordinary Yul call, with lexical function lookup. Validate
the declaration after Solidity constants have been inlined and execute its
body in the vendored semantics. Checks on nested scopes prevent shadowing.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

open Midfall.LoweringV3.QuotientRows
open YulSemantics (hoist lookupFun)

namespace Pow

def body : Block :=
  [.letDecl ["q_r"] (some (.lit (.number r))),
   .letDecl ["x2"] (some (.builtin .mulmod [.var "x", .var "x", .var "q_r"])),
   .assign ["z"] (.builtin .mulmod [.var "x",
     .builtin .mulmod [.var "x2", .var "x2", .var "q_r"], .var "q_r"])]

def decl (D : YulSemantics.Dialect) (eq : D.Op = Opcode) : FDecl D :=
  {params := ["x"], rets := ["z"], body := eq.symm ▸ body}

def word (x : U256) : U256 :=
  let x2 := wMulmodAt x x modulus
  wMulmodAt x (wMulmodAt x2 x2 modulus) modulus

def value (x : Value) : Value :=
  let x2 := times x.reduce x.reduce
  .field (times x.reduce (times x2 x2))

theorem value_eval (m : Memory) (x : Value) : (value x).eval m = word (x.eval m) := by
  let x2 : Value := .field (times x.reduce x.reduce)
  let x4 : Value := .field (times x2.reduce x2.reduce)
  have h2 : x2.eval m = wMulmodAt (x.eval m) (x.eval m) modulus := times_word x x m
  have h4 : x4.eval m = wMulmodAt (x2.eval m) (x2.eval m) modulus := times_word x2 x2 m
  have h := times_word x x4 m
  rw [h4, h2] at h
  exact h

variable {c : ExternalCalls} {gas : ExternalGas} {funs : FunEnv (Dialect c gas)}
  {V : VEnv (Dialect c gas)} {s t : EvmState} {usePow : Bool}

/-- The helper may be disabled. When enabled its actual lexical binding is
    checked, including the inlined modulus and every operation in its body. -/
def Available (usePow : Bool) (funs : FunEnv (Dialect c gas)) : Prop :=
  usePow = true → ∃ inner, lookupFun funs "q_pow5" = some (decl (Dialect c gas) rfl, inner)

def nonshadow (b : Block) : Bool :=
  b.all fun
    | .funDef n _ _ _ => n != "q_pow5"
    | _ => true

def present : Block → Bool
  | [] => false
  | .funDef n ps rs b :: rest =>
    if n = "q_pow5" then
      ps == ["x"] && rs == ["z"] && YulSemantics.SyntaxEq.stmtsBeq b body
    else present rest
  | _ :: rest => present rest

theorem hoist_miss {b : Block} (h : nonshadow b = true) :
    (hoist (Dialect c gas) b).find? (fun p => p.1 = "q_pow5") = none := by
  induction b with
  | nil => rfl
  | cons s b ih =>
    simp only [nonshadow, List.all_cons, Bool.and_eq_true] at h
    have rest := ih h.2
    unfold hoist at *
    cases s <;> try exact rest
    simpa [List.find?_cons, show _ ≠ "q_pow5" from by simpa using h.1] using rest

theorem hoist_hit {b : Block} (h : present b = true) :
    (hoist (Dialect c gas) b).find? (fun p => p.1 = "q_pow5") =
      some ("q_pow5", decl (Dialect c gas) rfl) := by
  induction b with
  | nil => contradiction
  | cons s b ih =>
    cases s <;> try exact ih h
    rename_i n ps rs code
    rw [present] at h
    split at h
    · subst n
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hb⟩ := h
      have eq := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hb
      subst code
      rfl
    · rename_i ne
      unfold hoist at *
      simpa [List.find?_cons, ne] using ih h

theorem Available.extend {b : Block} (ha : Available usePow funs)
    (h : nonshadow b = true) : Available usePow (hoist (Dialect c gas) b :: funs) := by
  intro hp
  obtain ⟨inner, hinner⟩ := ha hp
  refine ⟨inner, ?_⟩
  rw [lookupFun, hoist_miss h]
  exact hinner

theorem available_of_present {b : Block} (funs : FunEnv (Dialect c gas))
    (h : present b = true) : Available true (hoist (Dialect c gas) b :: funs) := by
  intro _
  refine ⟨hoist (Dialect c gas) b :: funs, ?_⟩
  rw [lookupFun, hoist_hit h]

private theorem body_exec (inner : FunEnv (Dialect c gas)) (x : U256) (t : EvmState) :
    ExecStmt (Dialect c gas) inner [("x", x), ("z", 0)] t (.block body)
      [("x", x), ("z", word x)] t .normal := by
  let fs := hoist (Dialect c gas) body :: inner
  let V0 : VEnv (Dialect c gas) := [("x", x), ("z", 0)]
  let V1 : VEnv (Dialect c gas) := ("q_r", modulus) :: V0
  let x2 := wMulmodAt x x modulus
  let V2 : VEnv (Dialect c gas) := ("x2", x2) :: V1
  have r1 : EvalExpr (Dialect c gas) fs V1 t (.var "q_r") (.vals [modulus] t) := Step.var rfl
  have x1 : EvalExpr (Dialect c gas) fs V1 t (.var "x") (.vals [x] t) := Step.var rfl
  have r2 : EvalExpr (Dialect c gas) fs V2 t (.var "q_r") (.vals [modulus] t) := Step.var rfl
  have x2v : EvalExpr (Dialect c gas) fs V2 t (.var "x2") (.vals [x2] t) := Step.var rfl
  have xv : EvalExpr (Dialect c gas) fs V2 t (.var "x") (.vals [x] t) := Step.var rfl
  have h1 : EvalExpr (Dialect c gas) fs V0 t (.lit (.number r)) (.vals [modulus] t) := Step.lit
  have h2 : EvalExpr (Dialect c gas) fs V1 t
      (.builtin .mulmod [.var "x", .var "x", .var "q_r"]) (.vals [x2] t) :=
    Step.builtinOk
      (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil r1) x1) x1) rfl
  have h4 : EvalExpr (Dialect c gas) fs V2 t
      (.builtin .mulmod [.var "x2", .var "x2", .var "q_r"])
      (.vals [wMulmodAt x2 x2 modulus] t) :=
    Step.builtinOk
      (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil r2) x2v) x2v) rfl
  have h5 : EvalExpr (Dialect c gas) fs V2 t (.builtin .mulmod [.var "x",
      .builtin .mulmod [.var "x2", .var "x2", .var "q_r"], .var "q_r"])
      (.vals [word x] t) :=
    Step.builtinOk
      (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil r2) h4) xv) rfl
  exact Step.block
    (Step.seqCons (Step.letVal (vars := ["q_r"]) h1 rfl)
      (Step.seqCons (Step.letVal (vars := ["x2"]) h2 rfl)
        (Step.seqCons (Step.assignVal (vars := ["z"]) h5 rfl) Step.seqNil)))

theorem call {args : List Expr} {x : U256} (available : Available true funs)
    (ha : EvalArgs (Dialect c gas) funs V s args (.vals [x] t)) :
    EvalExpr (Dialect c gas) funs V s (.call "q_pow5" args) (.vals [word x] t) := by
  obtain ⟨inner, lookup⟩ := available rfl
  exact Step.callOk ha lookup rfl (body_exec inner x t) (.inl rfl)

#assert_axioms call [propext, Quot.sound] native []
#assert_axioms value_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms available_of_present [propext, Quot.sound] native []

end Pow

end Midfall.CheckedGenerator.Vm.Execution
