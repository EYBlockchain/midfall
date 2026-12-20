import Midfall.Compiler.Coverage.Vm.ScopeCompact
import Midfall.Compiler.Coverage.Vm.ScopeCalls

/-! Full lexical coverage for the optimized Solidity numerator. The checker uses block depth 63 and its separate expression allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Tuned.Lexical
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope (Ctx Names S Prototypes Signature prototypes expressionAllowance)
open Backend
open Syntax.Typing
open Source (Body)
open Direct (Build Layout Write num)
open Optimized.Emit (Stats Generated identityName letOne assign plus mul load put add modulusAt
    eachWord zeroWords powerHelper sumHelper argumentDecl clear powers finish)
open Syntax.Access (OptimizerInput)

variable {db : Build} {k : Bool} {st : Stats} {g : Generated} {es : List Scope.E}
  {l : Vm.Plan} {D : Direct.Structured.Bindings} {O : Direct.Structured.Output}
  {fs pre tail code : Body} {s : S} {γ δ : Ctx} {φ : Prototypes} {op : YulSemantics.EVM.Op}
  {p q r n i j d m : Nat} {e x y z : Scope.E} {w u : String} {ps rs vs xs ys : Names}
  {rows : Direct.Gates} {row : Direct.Identity FrR} {label : Option Nat}

theorem body_sig (k : Bool) (st : Stats) (fs : Body) (hl : es.length = db.gs.length)
    (ht : st.tables = 0) :
    prototypes (body db fs k st es) = table db.gs.length k st := by
  have ha : prototypes [argumentDecl db fs] = [("qo_arguments",0,0)] := rfl
  have hf : prototypes [.exprStmt (.call "qo_arguments" []),finish db] = [] := rfl
  simp only [body,prototypes_append,helpers_sig db k st ht,definitions_sig db k hl,ha,setup_sig,calls_sig,
    hf,List.append_nil,table]

theorem body_scope (hg : Script.Geometry l db D O fs)
    (he : ∀ e ∈ es, Tuned.E db k st 32768 e) :
    Checked 62 (atlas db.gs.length k st) (body db fs k st es) := by
  have hd := ((helpers_scope db.gs.length k st hg.bounds.addresses.prime).append
    (definitions_scope hg he)).append (arguments_scope hg.bounds k st)
  rw [body,List.append_assoc _ _ [_,_],List.append_assoc _ _ (calls db k ++ _)]
  refine hd.followed (Checked.append (setup_scope hg k st) ?_)
  rw [setup_after]
  exact (calls_scope db k st).followed (Checked.cons (argument_call _ k st)
    (Checked.one (finish_scope hg.bounds k st)))

theorem reset (h : Tuned.E db k st d x) : Tuned.E db k {st with tables := 0} d x := by
  induction h with
  | lit h => exact .lit h
  | read w h => exact .read w h
  | plus _ _ hx hy => exact .plus hx hy
  | mul _ _ hx hy => exact .mul hx hy
  | neg _ hx => exact .neg hx
  | sub _ hx => exact .sub hx
  | power hp _ hx => exact .power hp hx
  | dot hp ha hb hz hn hw he => exact .dot hp ha hb hz hn hw he
  | conv hk ha hb hc hz hn hw he => exact .conv hk ha hb hc hz hn hw he
  | mono _ hd hx => exact .mono hx hd

theorem full (hg : Script.Geometry l db D O fs) (hs : Shape db fs g) :
    OptimizedScope db g.body := by
  obtain ⟨k,es,he,hl,hr⟩ := hs
  refine ⟨hg.bounds.addresses.prime,?_⟩
  let st := {g.stats with tables := 0}
  have he' : g.body = body db fs k st es := he
  rw [he',region_eq (d := 62),body_sig k st fs hl rfl]
  refine ⟨table_free ..,?_⟩
  rw [Ctx.enter,body_sig k st fs hl rfl]
  change Checked 62 { optimizerScope with functions := table db.gs.length k st ++ [] } _
  rw [List.append_nil]
  exact body_scope hg fun _ h => reset (hr _ h)

#assert_axioms body_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms reset [propext, Classical.choice, Quot.sound] native []
#assert_axioms full [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
