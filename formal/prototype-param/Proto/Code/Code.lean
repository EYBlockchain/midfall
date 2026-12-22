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

/-- `if c { revert(0, 0) }`. -/
abbrev ACode.guard (c : AExpr) : ACode := .ifNZ c [.revert0]

/-- The Yul statement `revert(0, 0)`. -/
def revertYul : Stmt EVM.Op := .exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])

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
/-- **Meaning** of one statement on call environment, variables and store. Never looks at an
    address: memory accesses read and write the slots their annotations name. -/
def ACode.sem (C : Ctx) (env : ExecEnv) : ACode → Vars → Store → Res
  | .letE x e, V, σ => .next ((x, e.eval env V σ) :: V) σ
  | .assign x e, V, σ => .next (vset V x (e.eval env V σ)) σ
  | .store _ r i e, V, σ => .next V (σ.set (.mem r i) (e.eval env V σ))
  | .copyCd _ r i src w, V, σ => .next V (Store.setCd σ r i w (src.eval env V σ).toNat env.calldata)
  | .copyM _ r i _ r' i' w, V, σ => .next V (Store.setM σ r i r' i' w)
  | .revert0, _, _ => .reject
  | .block b, V, σ => blockRes V (semL C env b V σ)
  | .ifNZ c b, V, σ => if c.eval env V σ ≠ 0 then blockRes V (semL C env b V σ) else .next V σ
  | .forN n init _ post body, V, σ =>
      match semL C env init V σ with
      | .next Vi σi => blockRes V (forIter (iterStep
          (fun i W τ => blockRes W (semL C env (body i) W τ))
          (fun i W τ => blockRes W (semL C env (post i) W τ))) n 0 Vi σi)
      | _ => .reject
  | .call decl rets f args inst, V, σ =>
      match C.F.lookup f with
      | none => .reject
      | some sig =>
          let Vf := fnEnv sig (args.map (AExpr.eval env V σ))
          match blockRes Vf (semL C env inst Vf σ) with
          | .next Ve σ' | .leave Ve σ' =>
              let rvs := sig.rets.map fun x => (look Ve x).getD 0
              .next (if decl then rets.zip rvs ++ V else vsetMany V rets rvs) σ'
          | .reject => .reject
  | .leave, V, σ => .leave V σ
  | .opaque id, V, σ => match C.OT id with
      | some e => e.sem env V σ
      | none => .reject
/-- **Meaning** of a list: sequential, the first non-normal result stops. -/
def semL (C : Ctx) (env : ExecEnv) : List ACode → Vars → Store → Res
  | [], V, σ => .next V σ
  | c :: cs, V, σ => match c.sem C env V σ with
      | .next V' σ' => semL C env cs V' σ'
      | r => r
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

/-- Join of two static states at the same scope. -/
def joinS (L : Layout) (S1 S2 : SState) : Except CErr SState :=
  if S1.ns = S2.ns then .ok ⟨S1.ns, kjoin S1.K S2.K, S1.D.join L S2.D⟩
  else fail "join of states with different scopes"

/-- Join of optional exit states (`none` is "no such exit"). -/
def joinO (L : Layout) : Option SState → Option SState → Except CErr (Option SState)
  | none, o => .ok o
  | o, none => .ok o
  | some a, some b => (joinS L a b).map some

/-- Restrict a state to the scope `ns`, which must be a suffix of its names (leaving a block). -/
def exitTo (ns : List String) (S' : SState) : Except CErr SState :=
  if S'.ns.drop (S'.ns.length - ns.length) = ns then
    .ok ⟨ns, S'.K.filter (fun p => decide (p.1 ∈ ns)), S'.D⟩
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

/-- The static state a helper body starts in. -/
def fnStart (sig : FnSig) (ks : List (Option U256)) (D : DSet) : SState :=
  ⟨sig.params ++ sig.rets, known (sig.params.zip ks) ++ sig.rets.map (·, 0), D⟩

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
      if e.ok C.L S && decide (x ∉ S.ns) then .ok ⟨some ⟨x :: S.ns, kset S.K x (e.stat S.K), S.D⟩, none⟩
      else if !e.ok C.L S then fail (e.why C.L S) else fail s!"let {x}: name already in scope"
  | .assign x e =>
      if e.ok C.L S && decide (x ∈ S.ns) then .ok ⟨some ⟨S.ns, kset S.K x (e.stat S.K), S.D⟩, none⟩
      else if !e.ok C.L S then fail (e.why C.L S) else fail s!"{x} := …: name not in scope"
  | .store a r i e =>
      if !(a.ok C.L S && e.ok C.L S) then fail (if !a.ok C.L S then a.why C.L S else e.why C.L S)
      else if !slotOk C.L r i then fail s!"mstore: slot {r}[{i}] outside its region"
      else if a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) then
        .ok ⟨some ⟨S.ns, S.K, S.D.write C.L (C.L.addr r i, 32) [(r, i)]⟩, none⟩
      else fail s!"mstore address is not statically the address {C.L.addr r i} of {r}[{i}]"
  | .copyCd dst r i src w =>
      if !(dst.ok C.L S && src.ok C.L S) then fail (if !dst.ok C.L S then dst.why C.L S else src.why C.L S)
      else if !decide (i + w ≤ (C.L.region r).words) then fail s!"calldatacopy: {r}[{i}..+{w}] outside its region"
      else if dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) then
        .ok ⟨some ⟨S.ns, S.K, S.D.write C.L (C.L.addr r i, 32 * w)
          ((List.range w).map fun k => (r, i + k))⟩, none⟩
      else fail s!"calldatacopy destination is not statically the address of {r}[{i}]"
  | .copyM dst r i src r' i' w =>
      if !(dst.ok C.L S && src.ok C.L S) then fail (if !dst.ok C.L S then dst.why C.L S else src.why C.L S)
      else if !decide (i + w ≤ (C.L.region r).words ∧ i' + w ≤ (C.L.region r').words) then
        fail s!"mcopy: a range outside its region"
      else if !(List.range w).all (fun k => S.D.has C.L r' (i' + k)) then
        fail s!"mcopy: source {r'}[{i'}..+{w}] not meaningful"
      else if dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) ∧
          src.stat S.K = some (BitVec.ofNat 256 (C.L.addr r' i')) then
        .ok ⟨some ⟨S.ns, S.K, S.D.write C.L (C.L.addr r i, 32 * w)
          ((List.range w).map fun k => (r, i + k))⟩, none⟩
      else fail s!"mcopy addresses are not statically those of {r}[{i}] and {r'}[{i'}]"
  | .revert0 => .ok ⟨none, none⟩
  | .block b => bindE (checkL C fs S 0 b) (exitBlock S.ns)
  | .ifNZ c b =>
      if !c.ok C.L S then fail (c.why C.L S)
      else match c.stat S.K with
        | some v => if v ≠ 0 then bindE (checkL C fs S 0 b) (exitBlock S.ns) else .ok ⟨some S, none⟩
        | none => bindE (checkL C fs S 0 b) fun Rb => bindE (exitBlock S.ns Rb) fun Rb' =>
            bindE (joinO C.L (some S) Rb'.nx) fun nx => .ok ⟨nx, Rb'.lv⟩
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
            let Sf := fnStart sig (args.map (AExpr.stat S.K)) S.D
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
                  .ok ⟨some ⟨rets ++ S.ns,
                    known (rets.zip rk) ++ S.K.filter (fun p => decide (p.1 ∉ rets)), Sr.D⟩, none⟩
                else fail s!"let … := {f}(…): result names"
              else if rets = [] then
                if sig.rets = [] then .ok ⟨some ⟨S.ns, S.K, Sr.D⟩, none⟩
                else fail s!"{f}(…) as a statement returns values"
              else if decide (rets.length = sig.rets.length) && decide rets.Nodup &&
                  rets.all (fun x => decide (x ∈ S.ns)) then
                .ok ⟨some ⟨S.ns, ksetMany S.K rets rk, Sr.D⟩, none⟩
              else fail s!"… := {f}(…): result names"
  | .leave =>
      match fs with
      | none => fail "leave outside a function"
      | some fns =>
          if S.ns.drop (S.ns.length - fns.length) = fns then
            .ok ⟨none, some ⟨fns, S.K.filter (fun p => decide (p.1 ∈ fns)), S.D⟩⟩
          else fail "leave: function scope not a suffix"
  | .opaque id =>
      match C.OT id with
      | none => fail s!"opaque block {id} not in the table"
      | some e => if e.pre S then .ok ⟨some (e.post S), none⟩
          else fail s!"opaque block {id}: precondition not met"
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
