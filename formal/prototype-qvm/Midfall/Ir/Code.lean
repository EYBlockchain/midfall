import Midfall.Ir.Expr

/-!
# Midfall.Ir.Code: the annotated code type, its erasure, and the site pass

## Purpose
The single type the generator produces (SPEC §5.3): Yul statements plus annotations. Each memory
access names its slot; a loop carries its count and its body annotated per iteration; a helper call
carries the helper's body annotated for that call site; a precompile call carries its site number.
Erasing the annotations (`emit`) gives the printed Yul, so the annotations cannot change what is
printed. The site pass (`sites`) checks that the site numbers count the precompile calls in program
order.

## Main definitions
* `FnSig`, `Fns`: the helper table (name to parameters, results, printed body).
* `CallIO`: the static data of a precompile call (address, input and output words).
* `OEntry`, `CtxOf`: a hand-proved block (printed code, static transfer, meaning) and the context
  (layout, helpers, hand-proved blocks). Both are parametric in the type of static states and of
  results, which are defined later (`Midfall.Ir.Check`, `Midfall.Ir.Sem`); `Ctx` fixes them.
* `ACode`, `ACode.emit`, `emitL`: the code type and its erasure.
* `emitFns`, `IsBlockOf`: the printed helper definitions, and the shape of a main block (the
  table's definitions and the erasure of the code, interleaved; SPEC §12.1, decision 40).
* `ACode.sites`, `sitesL`, `loopSites`: the site pass.
* `ACode.noFlag`, `noFlagL`: the code makes no flag call and has no hand-proved block (used by the
  check of a helper call, which then keeps the caller's flags).

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §5.3 (the code type and its erasure), §5.7 (hand-proved blocks), §3.3 (sites). Transcribed from
prototype round 4a, `Proto/Code/Code.lean`; `noFlag` is new (decision: flags across helper calls,
SPEC §5.5). `emitFns` and `IsBlockOf`: SPEC §12.1 ("Helpers"), PLAN §3 decision 40.
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM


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

/-- The static data of a precompile call: address, input words `inR[inI … inI+inW-1]` at the address
    expression `inE`, output words `outR[outI … outI+outW-1]` at `outE`. -/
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

/-- A hand-proved block (SPEC §5.7): its printed code, a static precondition on the check's state,
    the static state it leaves, and its meaning. `St` is the type of static states and `Rs` the type
    of the meaning's results; `Ctx` fixes them to `SState` and `Res`. Its contract (`OpaqueOk`,
    `OMono`, `OGhost`) is a hypothesis of the theorems that need it. -/
structure OEntry (St Rs : Type) where
  /-- The printed code. -/
  code  : List (Stmt EVM.Op)
  /-- It defines no function (so it hoists nothing into the enclosing scope). -/
  noFun : code.all notFunDef = true
  /-- What the check must know before the block. -/
  pre   : St → Bool
  /-- The static state after the block. -/
  post  : St → St
  /-- The meaning. -/
  sem   : ExecEnv → Vars → Store → Rs

/-- Everything the code is interpreted in, at static-state type `St` and result type `Rs`. -/
structure CtxOf (St Rs : Type) where
  /-- The memory layout. -/
  L  : Layout
  /-- The helper table. -/
  F  : Fns
  /-- The hand-proved blocks, by number. -/
  OT : Nat → Option (OEntry St Rs)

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
  | copyM (dst : AExpr) (r : RegionName) (i : Nat) (src : AExpr) (r' : RegionName) (i' : Nat)
      (w : Nat)
  /-- `revert(0, 0)`. -/
  | revert0
  /-- `{ body }`. -/
  | block (body : List ACode)
  /-- `if c { body }`. -/
  | ifNZ (c : AExpr) (body : List ACode)
  /-- `for { init } c { post 0 } { body 0 }`, run exactly `n` times; iteration `i` is annotated by
      `body i` and `post i`, which must erase to the same Yul as `body 0` and `post 0`. -/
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
  /-- `switch e case key 0 { arm 0 } … case key (n-1) { arm (n-1) } default { arm n }` (SPEC §7.1).
      Every switch the generator prints has a default. -/
  | switch (e : AExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List ACode)
  /-- The key load `extcodecopy(a, dst, 0x01, 32 * w)`: copies the key contract's code from byte 1
      to the read-only region (SPEC §7.1). -/
  | codeCopy (a dst : AExpr) (w : Nat)

/-- **The arm a switch selects** on the value `v`: the first case `j < n` whose key is `v`, else the
    default `n` (as the vendored `selectSwitch`). -/
def selSw (n : Nat) (key : Nat → Nat) (v : U256) : Nat :=
  ((List.range n).find? (fun j => decide (BitVec.ofNat 256 (key j) = v))).getD n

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
def ACode.emit {St Rs : Type} (OT : Nat → Option (OEntry St Rs)) : ACode → List (Stmt EVM.Op)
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
  | .forN _ init c post body => [.forLoop (emitL OT init) c.toYul (emitL OT (post 0)) (emitL OT
      (body 0))]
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
  | .switch e n key arm => [.switch e.toYul ((List.range n).map fun j =>
      (.number (key j), emitL OT (arm j))) (some (emitL OT (arm n)))]
  | .codeCopy a dst w =>
      [.exprStmt (.builtin .extcodecopy [a.toYul, dst.toYul, .lit (.number 1),
        .lit (.number (32 * w))])]
/-- **Erasure** of a list. -/
def emitL {St Rs : Type} (OT : Nat → Option (OEntry St Rs)) : List ACode → List (Stmt EVM.Op)
  | [] => []
  | c :: cs => c.emit OT ++ emitL OT cs
end

/-! ### The main block -/

/-- **The printed definitions of a helper table**, in table order: one `function` per entry, with
    the entry's parameters, results and printed body. -/
def emitFns (F : Fns) : List (Stmt EVM.Op) :=
  F.map fun p => .funDef p.1 p.2.params p.2.rets p.2.body

/-- **`b` is a main block for table `F` and code `p`** (SPEC §12.1; PLAN §3, decision 40): its
    top-level function definitions are the table's, in table order, and its other statements are
    the erasure of `p`, in order. Where the definitions sit among the statements is free: the
    generator prints the quotient helpers in the middle of the block
    (`templates/partials/verifier/QuotientAndLinearization.yul:47-49`). Definitions nested in inner
    blocks are not constrained here: they are part of the erasure. -/
structure IsBlockOf {St Rs : Type} (F : Fns) (OT : Nat → Option (OEntry St Rs)) (p : List ACode)
    (b : List (Stmt EVM.Op)) : Prop where
  /-- The top-level definitions of `b` are the table's, in order. -/
  defs : b.filter (fun s => !notFunDef s) = emitFns F
  /-- The other top-level statements of `b` are the erasure of the code, in order. -/
  code : b.filter notFunDef = emitL OT p

/-! ### Call sites -/

/-- The site pass of a loop: `k` more iterations from iteration `i`, each the body's sites then the
    post block's, from counter `n`. -/
def loopSites (fb fp : Nat → Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, n => some n
  | k + 1, i, n => match fb i n with
      | none => none
      | some m => match fp i m with
          | none => none
          | some m' => loopSites fb fp k (i + 1) m'

mutual
/-- **The site pass** of one statement from counter `n`: every call node must carry the counter as
    its site, which is then incremented; the result is the counter after the statement (`none` if a
    site is wrong). It visits all code, dead or not, in program order (loop iterations in order, the
    helper instance of each call site), so sites are distinct in the whole program and the sites of
    a statement form the interval `[n, result)`. -/
def ACode.sites : ACode → Nat → Option Nat
  | .callRevert s _, n => if s = n then some (n + 1) else none
  | .callFlag s _ _, n => if s = n then some (n + 1) else none
  | .block b, n => sitesL b n
  | .ifNZ _ b, n => sitesL b n
  | .forN k init _ post body, n => match sitesL init n with
      | none => none
      | some m => loopSites (fun i n => sitesL (body i) n) (fun i n => sitesL (post i) n) k 0 m
  | .call _ _ _ _ inst, n => sitesL inst n
  | .switch _ k _ arm, n => loopSites (fun j n => sitesL (arm j) n) (fun _ n => some n) (k + 1) 0 n
  | .codeCopy .., n
  | .letE .., n | .assign .., n | .store .., n | .copyCd .., n | .copyM .., n | .revert0, n
  | .leave, n | .opaque _, n | .ret .., n => some n
/-- The site pass of a list. -/
def sitesL : List ACode → Nat → Option Nat
  | [], n => some n
  | c :: cs, n => match c.sites n with
      | none => none
      | some m => sitesL cs m
end

mutual
/-- **The code makes no flag call and runs no hand-proved block**, on any path, in any loop
    iteration that runs, or in any helper instance it calls. Such code never writes the failure
    ghost (`ghost_noFlag` in `Midfall.Proofs.Lowering.Inv`), so a helper call whose instance has
    this property keeps the caller's flags (the `call` case of the check). -/
def ACode.noFlag : ACode → Bool
  | .callFlag .. => false
  | .opaque _ => false
  | .block b => noFlagL b
  | .ifNZ _ b => noFlagL b
  | .forN n init _ post body =>
      noFlagL init && (List.range n).all (fun i => noFlagL (body i) && noFlagL (post i))
  | .call _ _ _ _ inst => noFlagL inst
  | .switch _ n _ arm => (List.range (n + 1)).all fun j => noFlagL (arm j)
  | .letE .. | .assign .. | .store .. | .copyCd .. | .copyM .. | .revert0 | .leave
  | .callRevert .. | .ret .. | .codeCopy .. => true
/-- `noFlag` of every statement of a list. -/
def noFlagL : List ACode → Bool
  | [] => true
  | c :: cs => c.noFlag && noFlagL cs
end

mutual
/-- **The names a statement may assign** (a syntactic over-approximation): names it declares or
    assigns, call results, and the same for nested blocks, every loop iteration and the loop's
    `init` and `post` blocks. A helper's own names are not included (a call changes only its results
    in the caller's scope). A hand-proved block counts as assigning nothing: the frame lemma
    (`Midfall.Proofs.Coverage.Frame`) asks its table entries to keep every name. -/
def ACode.assigns : ACode → List String
  | .letE x _ | .assign x _ | .callFlag _ x _ => [x]
  | .call _ rets _ _ _ => rets
  | .block b | .ifNZ _ b => assignsL b
  | .forN n init _ post body =>
      assignsL init ++ (List.range n).flatMap (fun i => assignsL (body i) ++ assignsL (post i))
  | .switch _ n _ arm => (List.range (n + 1)).flatMap fun j => assignsL (arm j)
  | .store .. | .copyCd .. | .copyM .. | .revert0 | .leave | .opaque _ | .callRevert ..
  | .ret .. | .codeCopy .. => []
/-- `assigns` of a list. -/
def assignsL : List ACode → List String
  | [] => []
  | c :: cs => c.assigns ++ assignsL cs
end

end Midfall.Ir
