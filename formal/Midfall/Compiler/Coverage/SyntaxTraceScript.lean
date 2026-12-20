import Midfall.Compiler.Coverage.SyntaxTraceIteration

/-! Every actual generated transcript script preserves the modulus, success name and copied key. -/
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


variable {z₀ : Flow.Site}

theorem script (hz : z₀.Fits) (hb : Book key fs parent)
    (hx : Keys.Active xs) (hs : Saved (payload z₀.v z₀.bytes) h) :
    Runs key boundary fs xs h (z₀.code Flow.mismatch)
      (fun ys k => Keys.Active ys ∧ Saved (payload z₀.v z₀.bytes) k)
      (budget z₀.cost) := by
  obtain ⟨tail,ht,hr⟩ := hz.run false Flow.mismatch
  have he := hr z₀.cost le_rfl
  have hh : Runs key boundary fs xs h (z₀.code Flow.mismatch)
      (Finish (payload z₀.v z₀.bytes) xs.length
        (Flow.frame Flow.buf z₀.stop 160 false z₀.positions tail)) (budget z₀.cost) :=
    sound z₀.cost hb (Locals.initial hx) hs he (available hz)
  apply hh.weaken _ le_rfl
  exact fun _ _ h' => ⟨h'.1.active ht.fr ht.flag,h'.2⟩

#assert_axioms script [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
