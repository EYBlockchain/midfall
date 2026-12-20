import Midfall.Compiler.Coverage.SyntaxPatches
import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Backend.Replace

/-! Extract all interpolations from the Lagrange source and verify the patch at every value. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Patch
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Backend.Text (Prefix matchHead replaceLoop replaceChars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {ds new xs ys rest tail : Chars} {n k m : Nat}


variable {ctx : PartialCtx} {z : Bool}

structure Form where
  a : Chars
  b : Chars
  c : Chars
  d : Chars
  e : Chars
  f : Chars

def Form.render (t : Form) (k n m bound : Nat) : Chars :=
  t.a ++ (Nat.toDigits 10 k ++
    (t.b ++ (Text.hex (bound*32) ++
    (t.c ++ (Text.hex (m*32) ++
    (t.d ++ (Text.hex (n*32) ++
    (t.e ++ (Text.hex (m*32) ++ t.f)))))))))

def surface (z : Bool) : {f : Form // ∀ {ctx : PartialCtx},
    Envelope.Release ctx → (ctx.numInstances == 0) = z →
    (renderLagrange ctx).toList = f.render ctx.k ctx.numInstances ctx.numNegLagranges
      (ctx.numInstances+ctx.numNegLagranges)} := by
  cases z <;> refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,by
    intro ctx h hz
    rewrite [Text.extend_empty]
    delta renderLagrange
    simp only [h.gas,hz,Bool.false_eq_true,ite_true,ite_false,Text.extend_append]
    simp only [Text.extend,Text.hex_eq,Text.decimal_chars,Text.literalChars,Form.render]
    fill_runs⟩

def Form.ready (f : Form) :=
  Ready f.a && Ready f.b && Ready f.c && Ready f.d && Ready f.e && Ready f.f

def Form.changed (f : Form) :=
  Form.mk (revise f.a) (revise f.b) (revise f.c) (revise f.d) (revise f.e) (revise f.f)

theorem Form.chain {f : Form} (h : f.ready = true) (k n m bound : Nat) :
    Chain (f.render k n m bound) (f.changed.render k n m bound) := by
  simp only [ready,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  have hd := Chain.far (Far.digits (by decide : 1 < 10) (by decide) k)
  have hh (i : Nat) := Chain.far (Far.hex (i*32))
  exact (Chain.closed a).compose (hd.compose ((Chain.closed b).compose ((hh bound).compose
    ((Chain.closed c).compose ((hh m).compose ((Chain.closed d).compose ((hh n).compose
    ((Chain.closed e).compose ((hh m).compose (Chain.closed f))))))))))

theorem ready (z : Bool) : (surface z).val.ready = true := by
  cases z <;> kernel_rfl

def patched (z : Bool) := (surface z).val.changed


#assert_axioms surface [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.chain [propext, Classical.choice, Quot.sound] native []
#assert_axioms ready [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Patch
