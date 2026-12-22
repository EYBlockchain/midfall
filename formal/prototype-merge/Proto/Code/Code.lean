import Proto.Code.Expr

/-!
# Proto.Code.Code: annotated code, its erasure, its meaning, and the static check

## Purpose
The single annotated code type `ACode` that replaces round 1's two kernels (`Straight`, `Loop`):
Yul statements plus, at each memory access, the name of the slot the address is supposed to be.
Loops carry their annotated body PER ITERATION and helper calls carry the helper's body annotated
FOR THAT CALL SITE, so every annotation names one fixed slot. Erasing the annotations gives the
printed Yul (`emit`). The meaning `sem` is a total function that never looks at an address. The
check `check` is a partial evaluator that proves the annotations right by evaluating addresses at
check time, and reports where and why it fails.

## Main definitions
* `FnSig`, `Fns`: the helper table (name ↦ parameters, results, erased body).
* `OEntry`, `OTable`: hand-proved blocks with their static transfer and meaning.
* `Ctx`: layout, helper table, opaque table.
* `ACode`, `ACode.emit`, `emitL` (erasure).
* `Res`, `ACode.sem`, `semL` (meaning); `forIter`, `blockRes`.
* `CErr`, `CRes`, `ACode.check`, `checkL`, `loopChk` (the check).

## Main statements
None (definitions only); the soundness theorem is `Proto.Code.Sound`.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §5.3–§5.7; PLAN §5.6 (kernels). The coordinator's correction: per-iteration and per-call-site
annotations, meaning blind to addresses.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- Variable environments (the vendored `VEnv` of the EVM dialects). -/
abbrev Vars := List (String × U256)

/-- A helper's declaration as printed: parameters, results, and its body (plain Yul). -/
structure FnSig where
  /-- Parameter names. -/
  params : List String
  /-- Result names. -/
  rets   : List String
  /-- The printed body. -/
  body   : List (Stmt EVM.Op)

/-- The helper table. -/
abbrev Fns := List (String × FnSig)

/-- `s` is not a function definition (so it hoists nothing). -/
def notFunDef : Stmt EVM.Op → Bool
  | .funDef .. => false
  | _ => true

/-- Result of the meaning. -/
inductive Res
  /-- Normal end with variables and store. -/
  | next (V : Vars) (σ : Store)
  /-- `leave` with variables and store. -/
  | leave (V : Vars) (σ : Store)
  /-- The proof is rejected: the code must revert with empty data. -/
  | reject
  /-- The code returns the word `w` (and halts); `σ` is the store at that point, kept so that
      the failure ghost can be read (`Proto.Code.Mono`). -/
  | returned (w : U256) (σ : Store)

/-- **The failure ghost**: a store slot that no Yul variable or memory word names. The meaning
    sets it to 1 when a `callFlag` call fails; nothing else writes it. -/
def ghost : Slot := .var "#fail"

/-- The static data of a precompile call: address, input words `inR[inI … inI+inW-1]` at the
    address expression `inE`, output words `outR[outI … outI+outW-1]` at `outE`. -/
structure CallIO where
  /-- The precompile address (a literal). -/
  addr : Nat
  /-- The input address expression. -/
  inE : AExpr
  /-- The input region. -/
  inR : RegionName
  /-- The first input word. -/
  inI : Nat
  /-- The number of input words. -/
  inW : Nat
  /-- The output address expression. -/
  outE : AExpr
  /-- The output region. -/
  outR : RegionName
  /-- The first output word. -/
  outI : Nat
  /-- The number of output words. -/
  outW : Nat

/-- The bytes the precompile receives: the input words, big-endian, in order. -/
def CallIO.input (io : CallIO) (σ : Store) : List UInt8 :=
  Bytes.wordsBytes (fun j => σ (.mem io.inR (io.inI + j))) io.inW

/-- Output word `j` after the answer `out`: `out` copied over the old bytes of the output words
    (round 2's `overlay`: a short answer leaves the old bytes, a long one is cut). -/
def CallIO.answer (io : CallIO) (σ : Store) (out : List UInt8) (j : Nat) : U256 :=
  wordFrom (Bytes.overlay out (Bytes.wordsBytes (fun k => σ (.mem io.outR (io.outI + k))) io.outW))
    (32 * j)

/-- The answer has the expected length, compared as words (as `eq(returndatasize(), n)` does). -/
def CallIO.lenOk (io : CallIO) (out : List UInt8) : Bool :=
  decide (BitVec.ofNat 256 out.length = BitVec.ofNat 256 (32 * io.outW))

/-- The output slots. -/
def CallIO.outSlots (io : CallIO) : List (RegionName × Nat) :=
  (List.range io.outW).map fun k => (io.outR, io.outI + k)

/-- The store after the answer `out`: the output words as `answer` says, the rest unchanged. -/
def Store.setOut (σ : Store) (io : CallIO) (out : List UInt8) : Store := fun
  | .mem q j => if q = io.outR ∧ io.outI ≤ j ∧ j < io.outI + io.outW then io.answer σ out (j - io.outI)
      else σ (.mem q j)
  | s => σ s

/-- A hand-proved block: its printed code, a static precondition on the check's state, the static
    state it leaves, and its meaning. Its contract (`OpaqueOk`, in `Proto.Code.Sound`) is a
    hypothesis of the soundness theorem. -/
structure OEntry where
  /-- The printed code. -/
  code  : List (Stmt EVM.Op)
  /-- It defines no function (so it hoists nothing into the enclosing scope). -/
  noFun : code.all notFunDef = true
  /-- What the check must know before the block. -/
  pre   : SState → Bool
  /-- The static state after the block. -/
  post  : SState → SState
  /-- The meaning. -/
  sem   : ExecEnv → Vars → Store → Res

/-- The table of hand-proved blocks. -/
abbrev OTable := Nat → Option OEntry

/-- Everything the IR is interpreted in. -/
structure Ctx where
  /-- The memory layout. -/
  L  : Layout
  /-- The helper table. -/
  F  : Fns
  /-- The hand-proved blocks. -/
  OT : OTable

/-- **Annotated code.** -/
inductive ACode
  /-- `let x := e`. -/
  | letE (x : String) (e : AExpr)
  /-- `x := e`. -/
  | assign (x : String) (e : AExpr)
  /-- `mstore(a, e)`; `a` must statically be the address of `r[i]`. -/
  | store (a : AExpr) (r : RegionName) (i : Nat) (e : AExpr)
  /-- `calldatacopy(dst, src, 32 * w)`; `dst` must statically be the address of `r[i]`; writes
      `r[i] … r[i+w-1]`. -/
  | copyCd (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr) (w : Nat)
  /-- `mcopy(dst, src, 32 * w)` from `r'[i'…]` to `r[i…]`; both addresses statically known. -/
  | copyM (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr) (r' : RegionName) (i' : Nat) (w : Nat)
  /-- `revert(0, 0)`. -/
  | revert0
  /-- `{ body }`. -/
  | block (body : List ACode)
  /-- `if c { body }`. -/
  | ifNZ (c : AExpr) (body : List ACode)
  /-- `for { init } c { post 0 } { body 0 }`, run exactly `n` times; iteration `i` is annotated
      by `body i` and `post i`, which must erase to the same Yul as `body 0` and `post 0`. -/
  | forN (n : Nat) (init : List ACode) (c : AExpr) (post body : Nat → List ACode)
  /-- `[let] rets := f(args)` (or `f(args)` when `rets = []` and not `decl`); `inst` is `f`'s body
      annotated for this call site, and must erase to the table's body of `f`. -/
  | call (decl : Bool) (rets : List String) (f : String) (args : List AExpr) (inst : List ACode)
  /-- `leave`. -/
  | leave
  /-- A hand-proved block from the table. -/
  | opaque (id : Nat)
  /-- `if iszero(staticcall(gas(), A, in, 32·inW, out, 32·outW)) { revert(0, 0) }` followed by
      `if iszero(eq(returndatasize(), 32·outW)) { revert(0, 0) }`, at call site `site`. -/
  | callRevert (site : Nat) (io : CallIO)
  /-- `x := staticcall(gas(), A, in, 32·inW, out, 32·outW)` followed by
      `x := and(x, eq(returndatasize(), 32·outW))`, at call site `site`. -/
  | callFlag (site : Nat) (x : String) (io : CallIO)
  /-- `return(a, 0x20)`; `a` must statically be the address of `r[i]`. -/
  | ret (a : AExpr) (r : RegionName) (i : Nat)

/-- `if c { revert(0, 0) }`. -/
abbrev ACode.guard (c : AExpr) : ACode := .ifNZ c [.revert0]

/-- The Yul statement `revert(0, 0)`. -/
def revertYul : Stmt EVM.Op := .exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])

/-- The printed `staticcall(gas(), A, in, 32·inW, out, 32·outW)`. -/
def CallIO.scYul (io : CallIO) : Expr EVM.Op :=
  .builtin .staticcall [.builtin .gas [], .lit (.number io.addr), io.inE.toYul,
    .lit (.number (32 * io.inW)), io.outE.toYul, .lit (.number (32 * io.outW))]

/-- The printed `eq(returndatasize(), 32·outW)`. -/
def CallIO.lenYul (io : CallIO) : Expr EVM.Op :=
  .builtin .eq [.builtin .returndatasize [], .lit (.number (32 * io.outW))]

mutual
/-- **Erasure** of one annotated statement (a list: a hand-proved block is inlined). -/
def ACode.emit (OT : OTable) : ACode → List (Stmt EVM.Op)
  | .letE x e => [.letDecl [x] (some e.toYul)]
  | .assign x e => [.assign [x] e.toYul]
  | .store a _ _ e => [.exprStmt (.builtin .mstore [a.toYul, e.toYul])]
  | .copyCd dst _ _ src w =>
      [.exprStmt (.builtin .calldatacopy [dst.toYul, src.toYul, .lit (.number (32 * w))])]
  | .copyM dst _ _ src _ _ w =>
      [.exprStmt (.builtin .mcopy [dst.toYul, src.toYul, .lit (.number (32 * w))])]
  | .revert0 => [revertYul]
  | .block b => [.block (emitL OT b)]
  | .ifNZ c b => [.cond c.toYul (emitL OT b)]
  | .forN _ init c post body => [.forLoop (emitL OT init) c.toYul (emitL OT (post 0)) (emitL OT (body 0))]
  | .call decl rets f args _ =>
      if decl then [.letDecl rets (some (.call f (args.map AExpr.toYul)))]
      else if rets = [] then [.exprStmt (.call f (args.map AExpr.toYul))]
      else [.assign rets (.call f (args.map AExpr.toYul))]
  | .leave => [.leave]
  | .opaque id => match OT id with
      | some e => e.code
      | none => []
  | .callRevert _ io => [.cond (.builtin .iszero [io.scYul]) [revertYul],
      .cond (.builtin .iszero [io.lenYul]) [revertYul]]
  | .callFlag _ x io => [.assign [x] io.scYul, .assign [x] (.builtin .and [.var x, io.lenYul])]
  | .ret a _ _ => [.exprStmt (.builtin .ret [a.toYul, .lit (.number 32)])]
/-- **Erasure** of a list. -/
def emitL (OT : OTable) : List ACode → List (Stmt EVM.Op)
  | [] => []
  | c :: cs => c.emit OT ++ emitL OT cs
end

/-! ### Meaning -/

/-- Leaving a scope opened at `V` (Yul's `restore`). -/
def restoreV (V V' : Vars) : Vars := V'.drop (V'.length - V.length)

/-- The result of a block opened at `V`: the environment is restored on every exit. -/
def blockRes (V : Vars) : Res → Res
  | .next V' σ => .next (restoreV V V') σ
  | .leave V' σ => .leave (restoreV V V') σ
  | .reject => .reject
  | .returned w σ => .returned w σ

/-- Sequential multi-assignment (as the vendored `VEnv.setMany`). -/
def vsetMany (V : Vars) (xs : List String) (vs : List U256) : Vars :=
  (xs.zip vs).foldl (fun acc p => vset acc p.1 p.2) V

/-- `k` more iterations from iteration `i`: each is `step i`, the first non-normal result stops. -/
def forIter (step : Nat → Vars → Store → Res) : Nat → Nat → Vars → Store → Res
  | 0, _, V, σ => .next V σ
  | k + 1, i, V, σ => match step i V σ with
      | .next V' σ' => forIter step k (i + 1) V' σ'
      | r => r

/-- One iteration: the body block, then (after a normal end) the post block. -/
def iterStep (bodyR postR : Nat → Vars → Store → Res) (i : Nat) (V : Vars) (σ : Store) : Res :=
  match bodyR i V σ with
  | .next Vb σb => postR i Vb σb
  | r => r

/-- The store after `calldatacopy` of `w` words from calldata offset `src` to `r[i…]`. -/
def Store.setCd (σ : Store) (r : RegionName) (i w src : Nat) (cd : List UInt8) : Store := fun
  | .mem r' j => if r' = r ∧ i ≤ j ∧ j < i + w then wordFrom cd (src + 32 * (j - i)) else σ (.mem r' j)
  | s => σ s

/-- The store after `mcopy` of `w` words from `r'[i'…]` to `r[i…]` (all reads before writes). -/
def Store.setM (σ : Store) (r : RegionName) (i : Nat) (r' : RegionName) (i' w : Nat) : Store := fun
  | .mem q j => if q = r ∧ i ≤ j ∧ j < i + w then σ (.mem r' (i' + (j - i))) else σ (.mem q j)
  | s => σ s

/-- The helper environment: parameters bound to the arguments, results to zero. -/
def fnEnv (sig : FnSig) (vs : List U256) : Vars := sig.params.zip vs ++ sig.rets.map (·, 0)

mutual
/-- **Meaning** of one statement on call environment, precompile answers by site `ω`, variables
    and store. Never looks at an address: memory accesses read and write the slots their
    annotations name. A call at site `s` sends the input words to `ω s`; a failed `callFlag` sets
    its variable to 0 and the failure ghost to 1. -/
def ACode.sem (C : Ctx) (env : ExecEnv) (ω : Oracle) : ACode → Vars → Store → Res
  | .letE x e, V, σ => .next ((x, e.eval env V σ) :: V) σ
  | .assign x e, V, σ => .next (vset V x (e.eval env V σ)) σ
  | .store _ r i e, V, σ => .next V (σ.set (.mem r i) (e.eval env V σ))
  | .copyCd _ r i src w, V, σ => .next V (Store.setCd σ r i w (src.eval env V σ).toNat env.calldata)
  | .copyM _ r i _ r' i' w, V, σ => .next V (Store.setM σ r i r' i' w)
  | .revert0, _, _ => .reject
  | .block b, V, σ => blockRes V (semL C env ω b V σ)
  | .ifNZ c b, V, σ => if c.eval env V σ ≠ 0 then blockRes V (semL C env ω b V σ) else .next V σ
  | .forN n init _ post body, V, σ =>
      match semL C env ω init V σ with
      | .next Vi σi => blockRes V (forIter (iterStep
          (fun i W τ => blockRes W (semL C env ω (body i) W τ))
          (fun i W τ => blockRes W (semL C env ω (post i) W τ))) n 0 Vi σi)
      | r => blockRes V r
  | .call decl rets f args inst, V, σ =>
      match C.F.lookup f with
      | none => .reject
      | some sig =>
          let Vf := fnEnv sig (args.map (AExpr.eval env V σ))
          match blockRes Vf (semL C env ω inst Vf σ) with
          | .next Ve σ' | .leave Ve σ' =>
              let rvs := sig.rets.map fun x => (look Ve x).getD 0
              .next (if decl then rets.zip rvs ++ V else vsetMany V rets rvs) σ'
          | .reject => .reject
          | .returned w σ' => .returned w σ'
  | .leave, V, σ => .leave V σ
  | .opaque id, V, σ => match C.OT id with
      | some e => e.sem env V σ
      | none => .reject
  | .callRevert s io, V, σ => match ω s (BitVec.ofNat 256 io.addr) (io.input σ) with
      | none => .reject
      | some out => if io.lenOk out then .next V (Store.setOut σ io out) else .reject
  | .callFlag s x io, V, σ => match ω s (BitVec.ofNat 256 io.addr) (io.input σ) with
      | none => .next (vset V x 0) (σ.set ghost 1)
      | some out => .next (vset V x (b2w (io.lenOk out))) (Store.setOut σ io out)
  | .ret _ r i, _, σ => .returned (σ (.mem r i)) σ
/-- **Meaning** of a list: sequential, the first non-normal result stops. -/
def semL (C : Ctx) (env : ExecEnv) (ω : Oracle) : List ACode → Vars → Store → Res
  | [], V, σ => .next V σ
  | c :: cs, V, σ => match c.sem C env ω V σ with
      | .next V' σ' => semL C env ω cs V' σ'
      | r => r
end

/-! ### Call sites -/

/-- The site pass of a loop: `k` more iterations from iteration `i`, each the body's sites then
    the post block's, from counter `n`. -/
def loopSites (fb fp : Nat → Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, n => some n
  | k + 1, i, n => match fb i n with
      | none => none
      | some m => match fp i m with
          | none => none
          | some m' => loopSites fb fp k (i + 1) m'

mutual
/-- **The site pass** of one statement from counter `n`: every call node must carry the counter
    as its site, which is then incremented; the result is the counter after the statement (`none`
    if a site is wrong). It visits all code, dead or not, in program order (loop iterations in
    order, the helper instance of each call site), so sites are distinct in the whole program and
    the sites of a statement form the interval `[n, result)`. -/
def ACode.sites : ACode → Nat → Option Nat
  | .callRevert s _, n => if s = n then some (n + 1) else none
  | .callFlag s _ _, n => if s = n then some (n + 1) else none
  | .block b, n => sitesL b n
  | .ifNZ _ b, n => sitesL b n
  | .forN k init _ post body, n => match sitesL init n with
      | none => none
      | some m => loopSites (fun i n => sitesL (body i) n) (fun i n => sitesL (post i) n) k 0 m
  | .call _ _ _ _ inst, n => sitesL inst n
  | .letE .., n | .assign .., n | .store .., n | .copyCd .., n | .copyM .., n | .revert0, n
  | .leave, n | .opaque _, n | .ret .., n => some n
/-- The site pass of a list. -/
def sitesL : List ACode → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => match c.sites n with
      | none => none
      | some m => sitesL cs m
end

/-! ### The check -/

/-- A check failure: the path of statement indices to the failing statement, and why. -/
structure CErr where
  /-- Indices from the outermost list inwards. -/
  path : List Nat
  /-- The reason. -/
  msg  : String
  deriving Repr

/-- The result of a successful check: the static state at a normal end (`none`: no run ends
    normally) and at a `leave` (`none`: no run leaves). -/
structure CRes where
  /-- State at a normal end. -/
  nx : Option SState
  /-- State at a `leave`, restricted to the function's scope. -/
  lv : Option SState

/-- Fail with a message. -/
def fail {α : Type} (msg : String) : Except CErr α := .error ⟨[], msg⟩

/-- Prefix the error path with index `k`. -/
def atE {α : Type} (k : Nat) : Except CErr α → Except CErr α
  | .ok a => .ok a
  | .error e => .error ⟨k :: e.path, e.msg⟩

/-- Bind of the check monad, written out so that proofs can invert it. -/
def bindE {α β : Type} (x : Except CErr α) (f : α → Except CErr β) : Except CErr β :=
  match x with
  | .ok a => f a
  | .error e => .error e

/-- Known values on both paths. -/
def kjoin (K1 K2 : List (String × U256)) : List (String × U256) :=
  K1.filter fun p => decide (look K1 p.1 = some p.2) && decide (look K2 p.1 = some p.2)

/-- Flags on both paths; a clean side counts as "every variable" (its flags are not read). -/
def fjoin (S1 S2 : SState) : List String :=
  if S1.clean then S2.flags else if S2.clean then S1.flags
  else S1.flags.filter fun y => decide (y ∈ S2.flags)

/-- Join of two static states at the same scope. -/
def joinS (L : Layout) (S1 S2 : SState) : Except CErr SState :=
  if S1.ns = S2.ns then
    .ok ⟨S1.ns, kjoin S1.K S2.K, S1.D.join L S2.D, S1.clean && S2.clean, fjoin S1 S2⟩
  else fail "join of states with different scopes"

/-- Join of optional exit states (`none` is "no such exit"). -/
def joinO (L : Layout) : Option SState → Option SState → Except CErr (Option SState)
  | none, o => .ok o
  | o, none => .ok o
  | some a, some b => (joinS L a b).map some

/-- Restrict a state to the scope `ns`, which must be a suffix of its names (leaving a block). -/
def exitTo (ns : List String) (S' : SState) : Except CErr SState :=
  if S'.ns.drop (S'.ns.length - ns.length) = ns then
    .ok ⟨ns, S'.K.filter (fun p => decide (p.1 ∈ ns)), S'.D, S'.clean,
      S'.flags.filter (fun y => decide (y ∈ ns))⟩
  else fail "scope at block exit is not an extension of the scope at entry"

/-- Leave a block opened at scope `ns`: the normal exit is restricted, the leave exit kept. -/
def exitBlock (ns : List String) (R : CRes) : Except CErr CRes :=
  match R.nx with
  | none => .ok ⟨none, R.lv⟩
  | some S' => (exitTo ns S').map fun S'' => ⟨some S'', R.lv⟩

/-- Sequential `kset` (the static side of `vsetMany`). -/
def ksetMany (K : List (String × U256)) : List String → List (Option U256) → List (String × U256)
  | x :: xs, o :: os => ksetMany (kset K x o) xs os
  | _, _ => K

/-- Pairs whose value is known. -/
def known : List (String × Option U256) → List (String × U256)
  | [] => []
  | (x, some v) :: ps => (x, v) :: known ps
  | (_, none) :: ps => known ps

/-- `e` is a flag expression: if some call has failed, its value is 0 (`0`, a flag, or `and` with
    a flag expression on either side). -/
def isFlagE (S : SState) : AExpr → Bool
  | .lit 0 => true
  | .var y => decide (y ∈ S.flags)
  | .op2 .and a b => isFlagE S a || isFlagE S b
  | _ => false

/-- `c` is `iszero(e)` with `e` a flag expression: if `c` is 0, no call has failed. -/
def skipClean (S : SState) : AExpr → Bool
  | .op1 .iszero e => isFlagE S e
  | _ => false

/-- The flags after `x` gets a value that is (`b = true`) or is not a flag expression. -/
def setFlag (S : SState) (x : String) (b : Bool) : List String :=
  if b then x :: S.flags.filter (fun y => decide (y ≠ x)) else S.flags.filter (fun y => decide (y ≠ x))

/-- The state an `if c` body starts in: clean when `c ≠ 0` implies no call has failed. -/
def bodyS (S : SState) (c : AExpr) : SState :=
  if isFlagE S c then { S with clean := true } else S

/-- The state of the path that skips an `if c` body: clean when `c = 0` implies no failure. -/
def skipS (S : SState) (c : AExpr) : SState :=
  if skipClean S c then { S with clean := true } else S

/-- The parameters whose argument is a flag expression. -/
def paramFlags (S : SState) : List String → List AExpr → List String
  | p :: ps, a :: as => (if isFlagE S a then [p] else []) ++ paramFlags S ps as
  | _, _ => []

/-- The receiving variable is a flag when the helper's (single) result is a flag at its exit. -/
def retFlags (Sr : SState) (rets srets : List String) : List String :=
  match rets, srets with
  | [r], [q] => if q ∈ Sr.flags then [r] else []
  | _, _ => []

/-- The static state a helper body starts in: parameters known from the arguments, results 0
    (hence flags); clean as the caller; parameters whose argument is a flag expression are flags. -/
def fnStart (sig : FnSig) (ks : List (Option U256)) (D : DSet) (cl : Bool) (pf : List String) :
    SState :=
  ⟨sig.params ++ sig.rets, known (sig.params.zip ks) ++ sig.rets.map (·, 0), D, cl, pf ++ sig.rets⟩

/-- The address and slot checks of a call: input and output addresses statically those of the
    annotated words, the words inside their regions and meaningful (the output words too: when
    the answer is short, the old bytes stay and the meaning names them). -/
def ioOk (L : Layout) (S : SState) (io : CallIO) : Bool :=
  io.inE.ok L S && io.outE.ok L S
  && decide (io.inE.stat S.K = some (BitVec.ofNat 256 (L.addr io.inR io.inI)))
  && decide (io.outE.stat S.K = some (BitVec.ofNat 256 (L.addr io.outR io.outI)))
  && decide (io.inI + io.inW ≤ (L.region io.inR).words)
  && decide (io.outI + io.outW ≤ (L.region io.outR).words)
  && (List.range io.inW).all (fun j => S.D.has L io.inR (io.inI + j))
  && (List.range io.outW).all (fun j => S.D.has L io.outR (io.outI + j))

/-- Why `ioOk` fails (diagnostics only). -/
def ioWhy (L : Layout) (S : SState) (io : CallIO) : String :=
  if !io.inE.ok L S then io.inE.why L S
  else if !io.outE.ok L S then io.outE.why L S
  else if io.inE.stat S.K ≠ some (BitVec.ofNat 256 (L.addr io.inR io.inI)) then
    s!"call input address is not statically that of {io.inR}[{io.inI}]"
  else if io.outE.stat S.K ≠ some (BitVec.ofNat 256 (L.addr io.outR io.outI)) then
    s!"call output address is not statically that of {io.outR}[{io.outI}]"
  else if !decide (io.inI + io.inW ≤ (L.region io.inR).words) then "call input outside its region"
  else if !decide (io.outI + io.outW ≤ (L.region io.outR).words) then "call output outside its region"
  else if !(List.range io.inW).all (fun j => S.D.has L io.inR (io.inI + j)) then
    s!"call input {io.inR}[{io.inI}..+{io.inW}] not meaningful"
  else s!"call output {io.outR}[{io.outI}..+{io.outW}] not meaningful before the call"

/-- The static state after a call: the output words written. -/
def CallIO.after (L : Layout) (io : CallIO) (D : DSet) : DSet :=
  D.write L (L.addr io.outR io.outI, 32 * io.outW) io.outSlots

/-- The loop part of the check: `k` more iterations from iteration `i` at static state `S`,
    with leave exits accumulated in `acc`. At each head the condition must be statically known,
    non-zero while iterations remain and zero at the end. `chkB`/`chkP` check the body/post block
    of iteration `i`. -/
def loopChk (L : Layout) (c : AExpr) (chkB chkP : Nat → SState → Except CErr CRes) :
    Nat → Nat → SState → Option SState → Except CErr CRes
  | 0, i, S, acc =>
      if c.ok L S && decide (c.stat S.K = some 0) then .ok ⟨some S, acc⟩
      else atE i (fail "loop condition not statically zero after the last iteration")
  | k + 1, i, S, acc =>
      if c.ok L S = true then
        match c.stat S.K with
        | some v => if v ≠ 0 then
            bindE (atE i (chkB i S)) fun Rb =>
            bindE (joinO L acc Rb.lv) fun acc' =>
            match Rb.nx with
            | none => .ok ⟨none, acc'⟩
            | some Sb => bindE (atE i (chkP i Sb)) fun Rp =>
                if Rp.lv.isSome then atE i (fail "leave in a loop post block")
                else match Rp.nx with
                  | none => .ok ⟨none, acc'⟩
                  | some Sp => loopChk L c chkB chkP k (i + 1) Sp acc'
            else atE i (fail "loop condition statically zero before the last iteration")
        | none => atE i (fail "loop condition not known at check time")
      else atE i (fail "loop condition fails the expression check")

open YulSemantics.SyntaxEq in
mutual
/-- **The check of one statement** in function scope `fs` (`none` at top level) from static state
    `S`: its result, or where and why it fails. -/
def ACode.check (C : Ctx) (fs : Option (List String)) (S : SState) : ACode → Except CErr CRes
  | .letE x e =>
      if e.ok C.L S && decide (x ∉ S.ns) then
        .ok ⟨some ⟨x :: S.ns, kset S.K x (e.stat S.K), S.D, S.clean, setFlag S x (isFlagE S e)⟩, none⟩
      else if !e.ok C.L S then fail (e.why C.L S) else fail s!"let {x}: name already in scope"
  | .assign x e =>
      if e.ok C.L S && decide (x ∈ S.ns) then
        .ok ⟨some ⟨S.ns, kset S.K x (e.stat S.K), S.D, S.clean, setFlag S x (isFlagE S e)⟩, none⟩
      else if !e.ok C.L S then fail (e.why C.L S) else fail s!"{x} := …: name not in scope"
  | .store a r i e =>
      if !(a.ok C.L S && e.ok C.L S) then fail (if !a.ok C.L S then a.why C.L S else e.why C.L S)
      else if !slotOk C.L r i then fail s!"mstore: slot {r}[{i}] outside its region"
      else if a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) then
        .ok ⟨some { S with D := S.D.write C.L (C.L.addr r i, 32) [(r, i)] }, none⟩
      else fail s!"mstore address is not statically the address {C.L.addr r i} of {r}[{i}]"
  | .copyCd dst r i src w =>
      if !(dst.ok C.L S && src.ok C.L S) then fail (if !dst.ok C.L S then dst.why C.L S else src.why C.L S)
      else if !decide (i + w ≤ (C.L.region r).words) then fail s!"calldatacopy: {r}[{i}..+{w}] outside its region"
      else if dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) then
        .ok ⟨some { S with D := (S.D.write C.L (C.L.addr r i, 32 * w)
          ((List.range w).map fun k => (r, i + k))) }, none⟩
      else fail s!"calldatacopy destination is not statically the address of {r}[{i}]"
  | .copyM dst r i src r' i' w =>
      if !(dst.ok C.L S && src.ok C.L S) then fail (if !dst.ok C.L S then dst.why C.L S else src.why C.L S)
      else if !decide (i + w ≤ (C.L.region r).words ∧ i' + w ≤ (C.L.region r').words) then
        fail s!"mcopy: a range outside its region"
      else if !(List.range w).all (fun k => S.D.has C.L r' (i' + k)) then
        fail s!"mcopy: source {r'}[{i'}..+{w}] not meaningful"
      else if dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) ∧
          src.stat S.K = some (BitVec.ofNat 256 (C.L.addr r' i')) then
        .ok ⟨some { S with D := (S.D.write C.L (C.L.addr r i, 32 * w)
          ((List.range w).map fun k => (r, i + k))) }, none⟩
      else fail s!"mcopy addresses are not statically those of {r}[{i}] and {r'}[{i'}]"
  | .revert0 => .ok ⟨none, none⟩
  | .block b => bindE (checkL C fs S 0 b) (exitBlock S.ns)
  | .ifNZ c b =>
      if !c.ok C.L S then fail (c.why C.L S)
      else match c.stat S.K with
        | some v => if v ≠ 0 then bindE (checkL C fs S 0 b) (exitBlock S.ns) else .ok ⟨some S, none⟩
        | none => bindE (checkL C fs (bodyS S c) 0 b) fun Rb => bindE (exitBlock S.ns Rb) fun Rb' =>
            bindE (joinO C.L (some (skipS S c)) Rb'.nx) fun nx => .ok ⟨nx, Rb'.lv⟩
  | .forN n init c post body =>
      if !(List.range n).all (fun i => stmtsBeq (emitL C.OT (body i)) (emitL C.OT (body 0)) &&
          stmtsBeq (emitL C.OT (post i)) (emitL C.OT (post 0))) then
        fail "loop iterations do not erase to the same Yul"
      else bindE (checkL C fs S 0 init) fun Ri =>
        if Ri.lv.isSome then fail "leave in a loop init block"
        else match Ri.nx with
          | none => .ok ⟨none, none⟩
          | some Si => bindE (loopChk C.L c
              (fun i T => bindE (checkL C fs T 0 (body i)) (exitBlock T.ns))
              (fun i T => bindE (checkL C fs T 0 (post i)) (exitBlock T.ns)) n 0 Si none)
              (exitBlock S.ns)
  | .call decl rets f args inst =>
      match C.F.lookup f with
      | none => fail s!"call of {f}: not in the helper table"
      | some sig =>
          if !args.all (AExpr.ok C.L S) then fail s!"call of {f}: an argument fails the check"
          else if !(decide (args.length = sig.params.length) && decide (sig.params ++ sig.rets).Nodup) then
            fail s!"call of {f}: arity or parameter names"
          else if !stmtsBeq (emitL C.OT inst) sig.body then
            fail s!"call of {f}: the annotated instance does not erase to the helper's body"
          else
            let Sf := fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean (paramFlags S sig.params args)
            bindE (atE 0 (checkL C (some (sig.params ++ sig.rets)) Sf 0 inst)) fun Rf =>
            bindE (exitBlock Sf.ns Rf) fun Rf' =>
            bindE (joinO C.L Rf'.nx Rf'.lv) fun Sr? =>
            match Sr? with
            | none => .ok ⟨none, none⟩
            | some Sr =>
              let rk := sig.rets.map (look Sr.K)
              if decl then
                if decide (rets.length = sig.rets.length) && decide rets.Nodup &&
                    rets.all (fun x => decide (x ∉ S.ns)) then
                  .ok ⟨some ⟨rets ++ S.ns, known (rets.zip rk) ++ S.K, Sr.D, Sr.clean,
                    retFlags Sr rets sig.rets⟩, none⟩
                else fail s!"let … := {f}(…): result names"
              else if rets = [] then
                if sig.rets = [] then .ok ⟨some ⟨S.ns, S.K, Sr.D, Sr.clean, []⟩, none⟩
                else fail s!"{f}(…) as a statement returns values"
              else if decide (rets.length = sig.rets.length) && decide rets.Nodup &&
                  rets.all (fun x => decide (x ∈ S.ns)) then
                .ok ⟨some ⟨S.ns, ksetMany S.K rets rk, Sr.D, Sr.clean, retFlags Sr rets sig.rets⟩, none⟩
              else fail s!"… := {f}(…): result names"
  | .leave =>
      match fs with
      | none => fail "leave outside a function"
      | some fns =>
          if S.ns.drop (S.ns.length - fns.length) = fns then
            .ok ⟨none, some ⟨fns, S.K.filter (fun p => decide (p.1 ∈ fns)), S.D, S.clean,
              S.flags.filter (fun y => decide (y ∈ fns))⟩⟩
          else fail "leave: function scope not a suffix"
  | .opaque id =>
      match C.OT id with
      | none => fail s!"opaque block {id} not in the table"
      | some e => if e.pre S then .ok ⟨some (e.post S), none⟩
          else fail s!"opaque block {id}: precondition not met"
  | .callRevert _ io =>
      if ioOk C.L S io then .ok ⟨some { S with D := io.after C.L S.D }, none⟩
      else fail (ioWhy C.L S io)
  | .callFlag _ x io =>
      if !S.clean then fail s!"{x} := staticcall: a call is made while an earlier failure is untested"
      else if !decide (x ∈ S.ns) then fail s!"{x} := staticcall: name not in scope"
      else if ioOk C.L S io then
        .ok ⟨some ⟨S.ns, kset S.K x none, io.after C.L S.D, false, [x]⟩, none⟩
      else fail (ioWhy C.L S io)
  | .ret a r i =>
      if !S.clean then fail "return while an earlier failure is untested"
      else if a.ok C.L S && decide (a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i))) &&
          slotOk C.L r i && S.D.has C.L r i then .ok ⟨none, none⟩
      else fail s!"return: address not statically that of {r}[{i}], or the slot not meaningful"
/-- **The check of a list**, from index `k`. Code after a statement that never ends normally is
    dead and not checked. -/
def checkL (C : Ctx) (fs : Option (List String)) (S : SState) (k : Nat) :
    List ACode → Except CErr CRes
  | [] => .ok ⟨some S, none⟩
  | c :: cs => bindE (atE k (c.check C fs S)) fun R1 =>
      match R1.nx with
      | none => .ok ⟨none, R1.lv⟩
      | some S1 => bindE (checkL C fs S1 (k + 1) cs) fun R2 =>
          bindE (joinO C.L R1.lv R2.lv) fun lv => .ok ⟨R2.nx, lv⟩
end

end Proto.AC
