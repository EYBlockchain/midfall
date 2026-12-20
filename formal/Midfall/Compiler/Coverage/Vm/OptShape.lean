import Midfall.Compiler.Coverage.SyntaxOptimizerInput

/-! Structure shared by the optimized arithmetic, scope and memory proofs. A zero-sized typed scratch area leaves only existing contiguous views. -/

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

def pointer (b : Build) (k : Bool) (p : Nat) : Expr :=
  if k then CompactDirect.address b p else num p

def sumCall (b : Build) (k : Bool) (p q n : Nat) : Expr :=
  .call "qo_sum_exprs" [pointer b k p,pointer b k q,num (32*n)]

def matrix (b : Build) (p q t n : Nat) : Expr :=
  .call "qc_conv" [pointer b true p,pointer b true q,pointer b true t,num (32*n)]

def Existing (b : Build) (p : Nat) : Prop :=
  (∃ g ∈ b.gs, ∃ l ∈ Vm.slots g.2, p = b.layout.ptr l) ∨
    (∃ i < (Direct.pool b.gs).length, p = b.layout.constPtr i) ∨
    ∃ i < b.layout.stackWords, p = b.layout.stack + 32*i

def High (b : Build) := ∀ p, Existing b p → 4096 ≤ p

/-- Bound on an expression's arithmetic operations along any branch. -/
inductive E (b : Build) (k : Bool) (st : Stats) : Nat → Expr → Prop where
  | lit {a : Nat} : a < 2^256 → E b k st 0 (num a)
  | read {a : Nat} : Writes.Word a → Existing b a → E b k st 0 (Emit.load (num a))
  | plus {d : Nat} {x y : Expr} :
      E b k st d x → E b k st d y → E b k st (d+1) (Emit.plus x y)
  | mul {d : Nat} {x y : Expr} :
      E b k st d x → E b k st d y → E b k st (d+1) (Emit.mul x y)
  | neg {d : Nat} {x : Expr} :
      E b k st d x → E b k st (d+1) (Emit.neg x)
  | sub {d : Nat} {x : Expr} :
      E b k st d x → E b k st (d+1) (.builtin .sub [.var "qo_r",x])
  | power {d : Nat} {x : Expr} : 0 < st.powers →
      E b k st d x → E b k st (d+1) (.call "qo_pow5" [x])
  | dot {p q n : Nat} : 0 < st.dots → Writes.Word p → Writes.Word q → 0 < n → n ≤ 256 →
      (∀ i, i < n → Writes.Word (p + 32*i) ∧ Writes.Word (q + 32*i)) →
      (∀ i, i < n → Existing b (p + 32*i) ∧ Existing b (q + 32*i)) →
      E b k st 0 (sumCall b k p q n)
  | conv {p q t n : Nat} : k = true → Writes.Word p → Writes.Word q → Writes.Word t → 0 < n → n ≤ 32 →
      (∀ i j, i < n → j < n →
        Writes.Word (p + 32*(i+j)) ∧ Writes.Word (q + 32*i) ∧ Writes.Word (t + 32*j)) →
      (∀ i j, i < n → j < n →
        Existing b (p + 32*(i+j)) ∧ Existing b (q + 32*i) ∧ Existing b (t + 32*j)) →
      E b k st 0 (matrix b p q t n)
  | mono {x : Expr} {d n : Nat} : E b k st d x → d ≤ n → E b k st n x

def helpers (b : Build) (k : Bool) (st : Stats) : Block :=
  [Emit.zeroWords] ++
    (if 0 < st.powers then [Emit.powerHelper b.layout] else []) ++
    (if 0 < st.dots then [Emit.sumHelper b.layout] else []) ++
    (if k then [CompactDirect.convolution b.layout] else [])

def gate (b : Build) (k : Bool) (label : Option Nat) (e : Expr) (j : Nat) : Stmt :=
  let dst := num (b.layout.bucket label)
  let weight := Emit.load (num (b.layout.power (b.layout.count - 1 - j)))
  .funDef (Emit.identityName j) (if k then ["qc_temp"] else []) []
    [Emit.modulusAt b.layout,Emit.letOne "qo_e" e,
      Emit.put dst (Emit.plus (Emit.load dst) (Emit.mul weight (.var "qo_e")))]

def definitions (b : Build) (k : Bool) (es : List Expr) : Block :=
  (b.gs.zip es).zipIdx.map fun ((row,x),i) => gate b k row.1 x i

def setup (b : Build) (k : Bool) : Block :=
  if k then CompactDirect.setup b else Emit.setup b

def calls (b : Build) (k : Bool) : Block :=
  (List.range b.gs.length).map fun j =>
    .exprStmt (.call (Emit.identityName j) (if k then [.var "qc_base"] else []))

def body (b : Build) (fs : Block) (k : Bool) (st : Stats) (es : List Expr) : Block :=
  helpers b k st ++ definitions b k es ++ [Emit.argumentDecl b fs] ++
    setup b k ++ calls b k ++ [.exprStmt (.call "qo_arguments" []), Emit.finish b]

def Shape (b : Build) (fs : Block) (g : Generated) : Prop :=
  ∃ k es, g.body = body b fs k g.stats es ∧ es.length = b.gs.length ∧
    ∀ x ∈ es, E b k g.stats 32768 x



end Midfall.CheckedGenerator.Coverage.Tuned
