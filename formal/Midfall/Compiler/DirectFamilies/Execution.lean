import Midfall.Compiler.DirectFamilies.Middle

/-! Full Direct numerator theorem for the emitted Solidity/Yul slice.
The reference is the actual single-proof native identity computation
followed by the grouped reverse fold in the opening calculation.
The soundness theorem covers both outcomes of every LogUp inversion.
The validator checks code and symbolic arithmetic without any sample
field values or native result as input. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Source (Body Table)
open YulSemantics (Step FunEnv VEnv ExecStmt ExecStmts Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Fold

def code (cs : Table) (b : Build) (fs : Body) :=
  Inline.inlineContractConstants cs [.block (terms b fs)]

def guardedCode (cs : Table) (b : Build) (fs : Body) (O : Output) :=
  Inline.inlineContractConstants cs (guardBody O ++ [.block (terms b fs)])

theorem guardedCode_eq (cs : Table) (b : Build) (fs : Body) (O : Output) :
    guardedCode cs b fs O = guardBody O ++ code cs b fs := by
  have h := Inline.inlineScan_append 63 cs [] (guardBody O) [.block (terms b fs)]
  exact h.trans (congrArg (fun gs => gs ++ code cs b fs) (guard_closed cs O))

def folded (es : Terms r) (y : FrR) (i : Bucket) : FrR :=
  bucket i (linearizationFold y es.toList).1

structure Delivered (b : Build) (s t : EvmState) (y : FrR) (es : Terms r) : Prop where
  main : heap t b.dest = frWord (-folded es y none)
  buckets : ∀ i ∈ b.layout.buckets, heap t (b.layout.bucket i) = frWord (folded es y i)
  frame : Changes (modified b) s t

/-- A failed source inverse performs an immediate revert with no writes.
    Normal completion delivers the signed scalar and all selector outputs. -/
inductive Matches (b : Build) (s t : EvmState) (y : FrR) :
    Except Fault (Terms r) → Outcome → Prop
  | success {es} (h : Delivered b s t y es) : Matches b s t y (.ok es) .normal
  | inverse (h : t = {s with activeWords := t.activeWords, halted := some (.revert, [])}) :
      Matches b s t y (.error inverseFault) .halt

variable {b : Build} {B : Bindings} {O : Output} {m : Memory} {y : FrR} {s t : EvmState}
variable {fuel : Nat} {cs : Table} {fs : Body}
variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Dialect c g)) (V : VEnv (Dialect c g))

theorem verify_sound (ok : verify fuel cs b fs B O = true)
    (hmod : V.get "r" = some (word r)) (h : Setup b B m y s) :
    ∃ t, ExecStmts (Dialect c g) funs V s (code cs b fs) V t .normal ∧
      Delivered b s t y (rows b.gs B O m) ∧ Setup b B m y t := by
  obtain ⟨ws, cert⟩ := (verify_iff _ _ _ _ _ _).mp ok
  let body := terms b (closedFamilies cs fs)
  let env := YulSemantics.hoist (Dialect c g) body :: funs
  obtain ⟨u, hu, st, cf₁, hr⟩ := prefix_run env V cert.accepted h
  obtain ⟨v, hv, hb, cf₂⟩ := family_run env V cert hmod st hr
  obtain ⟨t, ht, hm, hc, cf₃⟩ := final_run env V cert.accepted _ hb
  have cf := (cf₁.trans cf₂).trans cf₃
  have he : ExecStmts (Dialect c g) env V s body V t .normal :=
    Sequence.append (Sequence.append hu hv) (Sequence.cons ht)
  refine ⟨t, ?_, ⟨hm, hc, cf⟩, h.preserved cert.accepted cf⟩
  rw [code, terms_closed]
  exact Sequence.cons (Sequence.scope he (by simp [YulSemantics.restore]))

variable {G : Type} {vk : VerifyingKey FrR G}

theorem verify_native (ok : verify fuel cs b fs B O = true)
    (ho : compile vk B.input = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some b.gs)
    (hmod : V.get "r" = some (word r)) (h : Setup b B m y s)
    (htri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m))
    (good : O.good m) :
    ∃ es t, native vk (B.input.args m) (B.input.values vk.cs m) = .ok es ∧
      ExecStmts (Dialect c g) funs V s (code cs b fs) V t .normal ∧
      Delivered b s t y es ∧ Setup b B m y t := by
  obtain ⟨t, run, post⟩ := verify_sound funs V ok hmod h
  refine ⟨rows b.gs B O m, t, ?_, run, post⟩
  rw [native_correct ho hg m htri, ite_eq_left good]
  rfl

theorem guarded (ok : verify fuel cs b fs B O = true) (valid : guardValid B O = true)
    (ho : compile vk B.input = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some b.gs)
    (hmod : V.get "r" = some (word r)) (h : Setup b B m y s)
    (htri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m)) :
    ∃ t o, ExecStmts (Dialect c g) funs V s (guardedCode cs b fs O) V t o ∧
      Matches b s t y (native vk (B.input.args m) (B.input.values vk.cs m)) o := by
  rw [guardedCode_eq]
  by_cases good : O.good m
  · obtain ⟨u, hu, same⟩ := guard_pass funs V h.inputs valid good
    obtain ⟨es, t, hn, ht, post, _⟩ :=
      verify_native funs V ok ho hg hmod (h.after same) htri good
    rw [hn]
    exact ⟨t, .normal, Sequence.append hu ht, .success
      ⟨post.main, post.buckets, (Changes.after same).trans post.frame⟩⟩
  · obtain ⟨t, ht, same⟩ := guard_fail funs V h.inputs valid good
    rw [native_correct ho hg m htri, ite_eq_right good]
    exact ⟨t, .halt, Sequence.stop ht (by decide) _, .inverse same⟩

theorem guarded_all (ok : verify fuel cs b fs B O = true) (valid : guardValid B O = true)
    (ho : compile vk B.input = .ok O)
    (hg : compileGates vk.cs vk.cs.gates.toList = some b.gs)
    (hmod : V.get "r" = some (word r)) (h : Setup b B m y s)
    (htri : lagrangeTriple vk (B.input.x.eval m) (B.input.xn.eval m) = .ok (B.input.lagrange m))
    (hc : c.Functional) (hgas : g.Functional) {W : VEnv (Dialect c g)} {o : Outcome}
    (run : ExecStmts (Dialect c g) funs V s (guardedCode cs b fs O) W t o) :
    W = V ∧ Matches b s t y (native vk (B.input.args m) (B.input.values vk.cs m)) o := by
  obtain ⟨_, _, he, hm⟩ := guarded funs V ok valid ho hg hmod h htri
  obtain ⟨rfl, rfl, rfl⟩ := ExecStmts.det (dialect_deterministic hc hgas) run he
  exact ⟨rfl, hm⟩

#assert_axioms verify_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

