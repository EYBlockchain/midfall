import Midfall.Compiler.Coverage.SyntaxTraceCalls

/-! The transcript squeeze reads its active buffer and writes two bounded words. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Midfall.Assumptions (r)
open Midfall.LoweringV3.TranscriptRows
open Vm.Execution (Code)
variable {σ τ ρ : Parser.Vars} {atom atom' : Parser.Atom} {value : Parser.Val}
  {tm fuel : Nat} {cell : Cell} {env : Funs} {code : Code}
  {res : Parser.Result} {events : List Parser.Effect} {es : List E}

variable {buf src dst : U256} {parent : Funs}


def squeezeVars (buf dst ret : U256) : Vars :=
  [("buf_len",.number buf),("mptr",.number dst),("ret",.number ret)]

def squeezed (buf dst : U256) : Vars :=
  ("r",.number (word r))::("h0",.unknown)::squeezeVars buf dst 4128

theorem hash (hv : get xs "buf_len" = some (.number buf))
    (hu : boundary + (buf-word boundary).toNat ≤ 2^256) (hd : 12 ≤ d) :
    Atom key boundary fs xs h
      (.builtin .keccak256 [num boundary,.builtin .sub [.var "buf_len",num boundary]])
      .unknown d := by
  refine Atom.binary (n := 8) (.num _ (by decide)) (Atom.binary (n := 2)
    (v := .number (buf-word boundary)) (.var hv (by decide)) (.num _ (by decide))
    (by decide) rfl (by decide)) (by decide) ?_ (by omega)
  change opHash boundary h [.number (word boundary),.number (buf-word boundary)] = _
  have hr : Range boundary (word boundary).toNat (buf-word boundary).toNat :=
    .inr (.inr ⟨le_rfl,hu⟩)
  simp only [opHash,hr,ite_true]

theorem squeeze_body (hu : boundary + (buf-word boundary).toNat ≤ 2^256)
    (hl : boundary ≤ dst.toNat) (he : dst.toNat+32 ≤ 2^256) :
    Runs key boundary fs (squeezeVars buf dst 0) h (squeezeToBody boundary r)
      (Exact (squeezed buf dst) (forget (forget h boundary 32) dst.toNat 32)) 64 := by
  apply Exec.thenExact (Exec.introOne (hash rfl hu (by decide)))
  apply Exec.thenExact (Exec.store (n := 2) (.num boundary (by decide))
    (.var (v := .unknown) rfl (by decide)) le_rfl (by decide) (by decide) (by decide))
  apply Exec.thenExact (Exec.introOne (Atom.num r (by decide)))
  have hs : Exec key boundary fs
      (("r",.number (word r))::("h0",.unknown)::squeezeVars buf dst 0)
      (forget h boundary 32)
      (.exprStmt (.builtin .mstore [.var "mptr",.builtin .mod [.var "h0",.var "r"]]))
      (Exact (("r",.number (word r))::("h0",.unknown)::squeezeVars buf dst 0)
        (forget (forget h boundary 32) dst.toNat 32)) 60 :=
    Exec.effect (Eval.store (n := 8) (.var (v := .number dst) rfl (by decide))
      (Atom.binary (n := 2) (v := .unknown) (.var (v := .unknown) rfl (by decide))
        (.var (v := .number (word r)) rfl (by decide)) (by decide) rfl (by decide))
      (by decide) (.inr (.inr ⟨hl,he⟩)) (by decide)) (fun _ _ hh => ⟨rfl,hh.2⟩)
  apply Exec.thenExact hs
  exact (Exec.setOne (Atom.plus (n := 2) (.num _ (by decide)) (.num _ (by decide))
    (by decide) (by decide))).one (by decide)

theorem Book.squeeze_run (hb : Book key fs parent) (hs : Saved cell h) (hd : 128 ≤ d)
    (hu : boundary + (buf-word boundary).toNat ≤ 2^256)
    (hl : boundary ≤ dst.toNat) (he : dst.toNat+32 ≤ 2^256)
    (ha : Away cell boundary 32) (ht : Away cell dst.toNat 32) :
    Finishes (applyFun (engine key boundary d) fs "squeeze_to" [.number buf,.number dst] h)
      (Ret cell (.lit (word boundary+32))) := by
  have hc : Exec key boundary parent (squeezeVars buf dst 0) h
      (.block (squeezeToBody boundary r))
      (Exact (squeezeVars buf dst 4128) (forget (forget h boundary 32) dst.toNat 32)) 65 :=
    Exec.exactBlock (squeeze_body hu hl he)
  apply hb.squeeze.run hc _ (by omega)
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨⟨_,rfl,rfl⟩,(hs.forget ha).forget ht⟩

#assert_axioms hash [propext, Classical.choice, Quot.sound] native []
#assert_axioms squeeze_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.squeeze_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
