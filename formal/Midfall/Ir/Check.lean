import Midfall.Ir.Sem

/-!
# Midfall.Ir.Check: the static check

## Purpose
The analysis that `gen` runs on its own output (SPEC §5.5). It walks the code once as a partial
evaluator over a static state: the names in scope, the variables whose value is known at check time,
the meaningful slots, and the flag discipline (no failed call is untested; which variables are 0 if
one has failed). It evaluates every address and every loop condition, walks each loop iteration by
iteration, checks each helper instance at its call site, and fails with the path of the statement
and the reason. `sound` (`Midfall.Proofs.Lowering.Sound`) says what acceptance buys.

## Main definitions
* `SState`: the static state. `slotOk`, `AExpr.ok`: the expression check. `romOk`: the check of a
  read of the read-only region, against the payload. `tabOk`: of a read of a fixed table;
  `AExpr.fits`: of a store into one.
* `ask`, `whyOf`, `AExpr.chk`, `ioChk`, `aroundChk`: the reasons of a failure, one function per
  check with the check's cases; `AExpr.why`, `ioWhy`: the reason as a message.
* `CErr`, `CRes`, `fail`, `atE`, `bindE`: the check's result and its monad.
* `kjoin`, `fjoin`, `joinS`, `joinO`, `exitTo`, `exitBlock`: joins and scope exits.
* `isFlagE`, `skipClean`, `setFlag`, `bodyS`, `skipS`, `paramFlags`, `retFlags`, `fnStart`,
  `callFlags`: the flag discipline.
* `ioOk`, `CallIO.after`: the static side of a precompile call.
* `loopChk`, `ACode.check`, `checkL`: the check. `accepts`: its Boolean verdict.

## Main statements
* `AExpr.chk_eq`, `ioChk_eq`, `aroundChk_eq`: the functions that give the reasons decide as the
  check. So the reason of a failure is that of a condition that fails.

## Proof strategy
For the three statements: the two sides are the same conjunction once `ask` and the sequence of
checks are read as Booleans (`ask_isOk`, `bind_isOk`); induction on the expression for
`AExpr.chk_eq`.

## Assumptions
None.

## References
SPEC §5.5 (the check), §3.3 (flags). Transcribed from prototype round 4a, `Proto/Code/Code.lean` and
`Proto/Code/Expr.lean`, with round 4b's fix (a declaring helper call forgets old known values of the
declared names) and the decided change on flags across helper calls (`callFlags`).
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

/-! ### Static state and the expression check -/

/-- **Static state of the check**: names in scope (innermost first), variable values known at check
    time, meaningful slots. -/
structure SState where
  /-- Names bound, innermost first. -/
  ns : List String
  /-- Variable values known statically. -/
  K  : List (String × U256)
  /-- Meaningful slots. -/
  D  : DSet
  /-- No call has failed on this path (the ghost slot `ghost` is 0). -/
  clean : Bool
  /-- When not clean: variables that are 0 if some call has failed. -/
  flags : List String

/-- Slot `r[i]` is a valid word of its region. -/
def slotOk (L : Layout) (r : RegionName) (i : Nat) : Bool := decide (i < (L.region r).words)

/-- **A read of the read-only region** at byte address `p` under the operator `o` (SPEC §7.1): the
    `o.len` leading bytes lie inside the region, the (at most two) words they touch are meaningful,
    and `o` applied to the payload's word at that offset is `w`. `p` need not be word-aligned. The
    payload's word may run past the region (zero-padded): `o` only looks at the leading bytes. -/
def romOk (L : Layout) (D : DSet) (p : U256) (o : RomOp) (w : Nat) : Bool :=
  match L.rom with
  | none => false
  | some ro =>
      decide (1 ≤ o.len ∧ o.len ≤ 32) &&
      decide ((L.region ro.name).base ≤ p.toNat) &&
      decide (p.toNat + o.len ≤ (L.region ro.name).base + 32 * (L.region ro.name).words) &&
      D.has L ro.name ((p.toNat - (L.region ro.name).base) / 32) &&
      D.has L ro.name ((p.toNat - (L.region ro.name).base + (o.len - 1)) / 32) &&
      decide (o.apply (ro.wordAt (p.toNat - (L.region ro.name).base)) =
        BitVec.ofNat 256 w)

/-- **A read of a fixed table** at byte address `p`: `p` is the address of word `i` of a table of
    the layout, that word was stored (it is meaningful), and `w` is its value in the table. The
    only stores the check accepts there are of that value (`ACode.check`, `AExpr.fits`). -/
def tabOk (L : Layout) (D : DSet) (p : U256) (o : RomOp) (w : Nat) : Bool :=
  decide (o = .word) && L.tabs.any fun t =>
    let i := (p.toNat - (L.region t.1).base) / 32
    decide (p.toNat = L.addr t.1 i) && decide (t.2[i]? = some w) && D.has L t.1 i

/-- **`e` may be stored into word `i` of the fixed table `r`**: `r` is not the read-only region,
    and `e` is statically the value every table called `r` has at `i`. -/
def AExpr.fits (L : Layout) (K : List (String × U256)) (r : RegionName) (i : Nat) (e : AExpr) :
    Bool :=
  (match L.rom with | some ro => decide (r ≠ ro.name) | none => true) &&
  L.tabs.all fun t => decide (t.1 ≠ r) ||
    match t.2[i]? with
    | some v => decide (e.stat K = some (BitVec.ofNat 256 v))
    | none => true

/-- **The expression check**: every variable read is in scope; every `load` has its address
    statically equal to its annotated slot's address, the slot valid and meaningful. -/
def AExpr.ok (L : Layout) (S : SState) : AExpr → Bool
  | .lit _ | .cdsize => true
  | .var x => decide (x ∈ S.ns)
  | .load a r i => a.ok L S && decide (a.stat S.K = some (BitVec.ofNat 256 (L.addr r i)))
      && slotOk L r i && S.D.has L r i
  | .cd a => a.ok L S
  | .op1 _ a => a.ok L S
  | .op2 _ a b => a.ok L S && b.ok L S
  | .op3 _ a b n => a.ok L S && b.ok L S && n.ok L S
  | .keccak a n r i w => a.ok L S && n.ok L S
      && decide (a.stat S.K = some (BitVec.ofNat 256 (L.addr r i)))
      && decide (n.stat S.K = some (BitVec.ofNat 256 (32 * w)))
      && decide (i + w ≤ (L.region r).words) && (List.range w).all (fun j => S.D.has L r (i + j))
  | .rom o a w => a.ok L S && match a.stat S.K with
      | some p => romOk L S.D p o w || tabOk L S.D p o w
      | none => false
  | .ext _ a => a.ok L S

/-! ### The reasons of a failed check

The check decides with Booleans (`AExpr.ok`, `ioOk`), which the proofs unfold. The reason of a
failure comes from one more function per check, `AExpr.chk` and `ioChk`, which has the same cases in
the same order and gives a reason for each condition. That it decides the same is a theorem
(`AExpr.chk_eq`, `ioChk_eq`), so the two cannot drift apart: when the check fails, so does `chk`,
and its reason is the one of its first condition that fails. -/

/-- `.ok ()` when `b` holds, else the failure with the reason `msg`. -/
def ask (b : Bool) (msg : String) : Except String Unit := if b then .ok () else .error msg

/-- The reason of a failed result. A success has none (`"no failure"`); the check asks for a reason
    only after a failure. -/
def whyOf : Except String Unit → String
  | .ok () => "no failure"
  | .error msg => msg

/-- `ask b msg` succeeds exactly when `b` holds. -/
theorem ask_isOk (b : Bool) (msg : String) : (ask b msg).isOk = b := by
  cases b <;> rfl

/-- A sequence of two checks succeeds exactly when both do. -/
theorem bind_isOk {β : Type} (x : Except String Unit) (f : Unit → Except String β) :
    (x >>= f).isOk = (x.isOk && (f ()).isOk) := by
  cases x <;> rfl

/-- **The expression check with its reasons**: the cases of `AExpr.ok` in the same order, each
    condition with the reason it fails. It succeeds exactly when `AExpr.ok` holds
    (`AExpr.chk_eq`). -/
def AExpr.chk (L : Layout) (S : SState) : AExpr → Except String Unit
  | .lit _ | .cdsize => .ok ()
  | .var x => ask (decide (x ∈ S.ns)) s!"variable {x} not in scope"
  | .load a r i => do
      a.chk L S
      ask (decide (a.stat S.K = some (BitVec.ofNat 256 (L.addr r i))))
        (match a.stat S.K with
         | none => s!"mload address for {r}[{i}] not known at check time"
         | some v => s!"mload address {v.toNat} is not the address {L.addr r i} of {r}[{i}]")
      ask (slotOk L r i) s!"slot {r}[{i}] outside its region"
      ask (S.D.has L r i) s!"slot {r}[{i}] read but not meaningful (overwritten since)"
  | .cd a => a.chk L S
  | .op1 _ a => a.chk L S
  | .op2 _ a b => do a.chk L S; b.chk L S
  | .op3 _ a b n => do a.chk L S; b.chk L S; n.chk L S
  | .keccak a n r i w => do
      a.chk L S
      n.chk L S
      ask (decide (a.stat S.K = some (BitVec.ofNat 256 (L.addr r i))))
        s!"keccak256 address is not statically the address of {r}[{i}]"
      ask (decide (n.stat S.K = some (BitVec.ofNat 256 (32 * w))))
        s!"keccak256 length is not statically {32 * w}"
      ask (decide (i + w ≤ (L.region r).words)) s!"keccak256: {r}[{i}..+{w}] outside its region"
      ask ((List.range w).all (fun j => S.D.has L r (i + j)))
        s!"keccak256: a word of {r}[{i}..+{w}] not meaningful"
  | .rom o a w => do
      a.chk L S
      ask (match a.stat S.K with
          | some p => romOk L S.D p o w || tabOk L S.D p o w
          | none => false) s!"read-only load of value {w} not verified"
  | .ext _ a => a.chk L S

/-- **The reasons decide as the check**: `AExpr.chk` succeeds exactly when `AExpr.ok` holds. So the
    reason a failed check gives is that of a condition of `AExpr.ok` that fails. -/
theorem AExpr.chk_eq (L : Layout) (S : SState) (e : AExpr) : (e.chk L S).isOk = e.ok L S := by
  -- Strategy: induction on the expression; in each case both sides are the same conjunction once
  -- `ask` and the sequence are read as Booleans. The read-only case compares two `match`es on the
  -- static address, which agree by `rfl`.
  induction e <;> simp only [AExpr.chk, AExpr.ok, ask_isOk, bind_isOk, Bool.and_assoc, *] <;> rfl

/-- **Why an expression fails the check**: the reason `AExpr.chk` gives. Diagnostics only. -/
def AExpr.why (L : Layout) (S : SState) (e : AExpr) : String := whyOf (e.chk L S)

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

/-- Join of two static states at the same scope. The layout is not used (the slot sets are joined
    byte by byte, `DSet.join`); it is kept so that the many statements about joins keep their
    form. -/
def joinS (_L : Layout) (S1 S2 : SState) : Except CErr SState :=
  if S1.ns = S2.ns then
    .ok { ns := S1.ns, K := kjoin S1.K S2.K, D := S1.D.join S2.D,
          clean := S1.clean && S2.clean, flags := fjoin S1 S2 }
  else fail "join of states with different scopes"

/-- Join of optional exit states (`none` is "no such exit"). -/
def joinO (L : Layout) : Option SState → Option SState → Except CErr (Option SState)
  | none, o => .ok o
  | o, none => .ok o
  | some a, some b => (joinS L a b).map some

/-- Restrict a state to the scope `ns`, which must be a suffix of its names (leaving a block). -/
def exitTo (ns : List String) (S' : SState) : Except CErr SState :=
  if S'.ns.drop (S'.ns.length - ns.length) = ns then
    .ok { ns := ns, K := S'.K.filter (fun p => decide (p.1 ∈ ns)), D := S'.D,
          clean := S'.clean, flags := S'.flags.filter (fun y => decide (y ∈ ns)) }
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

/-- `e` is a flag expression: if some call has failed, its value is 0 (`0`, a flag, or `and` with a
    flag expression on either side). -/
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
  if b then x :: S.flags.filter (fun y => decide (y ≠ x)) else S.flags.filter (fun y => decide (y ≠
      x))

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

/-- Whether no failure is untested after a helper call whose instance is `inst`, called from `S`,
    whose body exits at `Sr`. If the instance makes no flag call (`noFlagL`), the ghost is the same
    before and after the call, so the call is clean when the caller was or the helper's exit is;
    otherwise only when the helper's exit is. -/
def callClean (inst : List ACode) (S Sr : SState) : Bool :=
  if noFlagL inst then S.clean || Sr.clean else Sr.clean

/-- The flags after a helper call (decision of round 4: flags across helper calls). The receiving
    variable of a single result that is a flag at the helper's exit is a flag. If the instance makes
    no flag call, the ghost does not change during the call, so the
    caller's flags stay flags, except those the call assigns (`rets`); otherwise they are dropped
    (the helper may make a call that fails, after which they are no longer 0). -/
def callFlags (inst : List ACode) (S Sr : SState) (rets srets : List String) : List String :=
  retFlags Sr rets srets ++
    (if noFlagL inst then S.flags.filter (fun y => decide (y ∉ rets)) else [])

/-- The static state a helper body starts in: parameters known from the arguments, results 0 (hence
    flags); clean as the caller; parameters whose argument is a flag expression are flags. -/
def fnStart (sig : FnSig) (ks : List (Option U256)) (D : DSet) (cl : Bool) (pf : List String) :
    SState :=
  { ns := sig.params ++ sig.rets, K := known (sig.params.zip ks) ++ sig.rets.map (·, 0), D := D,
    clean := cl, flags := pf ++ sig.rets }

/-- The address and slot checks of a call: input and output addresses statically those of the
    annotated words, the input length statically `32 * inW`, the words inside their regions and
    meaningful (the output words too: when the answer is short, the old bytes stay and the meaning
    names them). -/
def ioOk (L : Layout) (S : SState) (io : CallIO) : Bool :=
  io.inE.ok L S && io.outE.ok L S
  && decide (io.inE.stat S.K = some (BitVec.ofNat 256 (L.addr io.inR io.inI)))
  && decide (io.outE.stat S.K = some (BitVec.ofNat 256 (L.addr io.outR io.outI)))
  && decide (io.inI + io.inW ≤ (L.region io.inR).words)
  && decide (io.outI + io.outW ≤ (L.region io.outR).words)
  && (List.range io.inW).all (fun j => S.D.has L io.inR (io.inI + j))
  && (List.range io.outW).all (fun j => S.D.has L io.outR (io.outI + j))
  && !L.isRom io.outR
  && io.lenE.ok L S && decide (io.lenE.stat S.K = some (BitVec.ofNat 256 (32 * io.inW)))

/-- **The address and slot checks of a call, with their reasons**: the conditions of `ioOk` in the
    same order. It succeeds exactly when `ioOk` holds (`ioChk_eq`). -/
def ioChk (L : Layout) (S : SState) (io : CallIO) : Except String Unit := do
  io.inE.chk L S
  io.outE.chk L S
  ask (decide (io.inE.stat S.K = some (BitVec.ofNat 256 (L.addr io.inR io.inI))))
    s!"call input address is not statically that of {io.inR}[{io.inI}]"
  ask (decide (io.outE.stat S.K = some (BitVec.ofNat 256 (L.addr io.outR io.outI))))
    s!"call output address is not statically that of {io.outR}[{io.outI}]"
  ask (decide (io.inI + io.inW ≤ (L.region io.inR).words)) "call input outside its region"
  ask (decide (io.outI + io.outW ≤ (L.region io.outR).words)) "call output outside its region"
  ask ((List.range io.inW).all (fun j => S.D.has L io.inR (io.inI + j)))
    s!"call input {io.inR}[{io.inI}..+{io.inW}] not meaningful"
  ask ((List.range io.outW).all (fun j => S.D.has L io.outR (io.outI + j)))
    s!"call output {io.outR}[{io.outI}..+{io.outW}] not meaningful before the call"
  ask (!L.isRom io.outR) s!"call output {io.outR}[{io.outI}] is in the read-only region"
  io.lenE.chk L S
  ask (decide (io.lenE.stat S.K = some (BitVec.ofNat 256 (32 * io.inW))))
    s!"call input length is not statically {32 * io.inW}"

/-- **The reasons of a call decide as its check**: `ioChk` succeeds exactly when `ioOk` holds. -/
theorem ioChk_eq (L : Layout) (S : SState) (io : CallIO) : (ioChk L S io).isOk = ioOk L S io := by
  simp only [ioChk, ioOk, bind_isOk, ask_isOk, AExpr.chk_eq, Bool.and_assoc]

/-- Why `ioOk` fails: the reason `ioChk` gives. Diagnostics only. -/
def ioWhy (L : Layout) (S : SState) (io : CallIO) : String := whyOf (ioChk L S io)

/-- The static state after a call: the output words written. -/
def CallIO.after (L : Layout) (io : CallIO) (D : DSet) : DSet :=
  D.write L io.outR io.outI io.outW

/-- The loop part of the check: `k` more iterations from iteration `i` at static state `S`, with
    leave exits accumulated in `acc`. At each head the condition must be statically known, non-zero
    while iterations remain and zero at the end. `chkB`/`chkP` check the body/post block of
    iteration `i`. -/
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

/-- The static state after `let x := e`. -/
def SState.letS (S : SState) (x : String) (e : AExpr) : SState :=
  { ns := x :: S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
    flags := setFlag S x (isFlagE S e) }

/-- The static state after `x := e`. -/
def SState.setS (S : SState) (x : String) (e : AExpr) : SState :=
  { ns := S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
    flags := setFlag S x (isFlagE S e) }

/-- **The check of the expression around a call in an expression, with its reasons**: the name `h`
    of the call's result is new and not the key's address variable, and the expression `e` passes
    the check with `h` in scope. The conditions of that case of `ACode.check`, in the same order
    (`aroundChk_eq`). -/
def aroundChk (L : Layout) (S : SState) (h : String) (e : AExpr) : Except String Unit := do
  ask (decide (h ∉ S.ns)) s!"the name {h} of its result is already in scope"
  ask (L.varFree h) s!"the name {h} of its result is the key's address variable"
  e.chk L { S with ns := h :: S.ns }

/-- `aroundChk` succeeds exactly when the conditions of `ACode.check` on a call in an expression
    hold. -/
theorem aroundChk_eq (L : Layout) (S : SState) (h : String) (e : AExpr) :
    (aroundChk L S h e).isOk =
      (decide (h ∉ S.ns) && L.varFree h && e.ok L { S with ns := h :: S.ns }) := by
  simp only [aroundChk, bind_isOk, ask_isOk, AExpr.chk_eq, Bool.and_assoc]

/-- **The code writes nothing and always ends normally**, from the static state `S`: it is a list of
    `let`s and assignments that pass the check, and of `if`s whose condition is statically zero. The
    bodies of these `if`s never run and are not looked at.

    This is the form of a helper that is called inside an expression: `sum_exprs` of the direct
    quotient, whose `if` holds a call that never runs and that keeps solc from copying the helper to
    every call. -/
def pureOk (L : Layout) : SState → List ACode → Bool
  | _, [] => true
  | S, .letE x e :: cs => e.ok L S && decide (x ∉ S.ns) && L.varFree x && pureOk L (S.letS x e) cs
  | S, .assign x e :: cs =>
      e.ok L S && decide (x ∈ S.ns) && L.varFree x && pureOk L (S.setS x e) cs
  | S, .ifNZ c _ :: cs => c.ok L S && decide (c.stat S.K = some 0) && pureOk L S cs
  | _, _ => false

open YulSemantics.SyntaxEq in
mutual
/-- **The check of one statement** in function scope `fs` (`none` at top level) from static state
    `S`: its result, or where and why it fails. -/
def ACode.check (C : Ctx) (fs : Option (List String)) (S : SState) : ACode → Except CErr CRes
  | .letE x e =>
      if e.ok C.L S && decide (x ∉ S.ns) && C.L.varFree x then
        .ok ⟨some { ns := x :: S.ns, K := kset S.K x (e.stat S.K), D := S.D,
                    clean := S.clean, flags := setFlag S x (isFlagE S e) }, none⟩
      else if !e.ok C.L S then fail (e.why C.L S)
      else if !C.L.varFree x then fail s!"let {x}: the key's address variable"
      else fail s!"let {x}: name already in scope"
  | .let0 x =>
      if decide (x ∉ S.ns) && C.L.varFree x then .ok ⟨some (S.letS x (.lit 0)), none⟩
      else fail s!"let {x}: name already in scope, or the key's address variable"
  | .assign x e =>
      if e.ok C.L S && decide (x ∈ S.ns) && C.L.varFree x then
        .ok ⟨some { ns := S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
                    flags := setFlag S x (isFlagE S e) }, none⟩
      else if !e.ok C.L S then fail (e.why C.L S)
      else if !C.L.varFree x then fail s!"{x} := …: the key's address variable"
      else fail s!"{x} := …: name not in scope"
  | .store a r i e =>
      if !(a.ok C.L S && e.ok C.L S) then fail (if !a.ok C.L S then a.why C.L S else e.why C.L S)
      else if !(slotOk C.L r i && (!C.L.isRom r || e.fits C.L S.K r i)) then
        fail s!"mstore: slot {r}[{i}] outside its region, read-only, or not the table's value"
      else if a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) then
        .ok ⟨some { S with D := S.D.write C.L r i 1 }, none⟩
      else fail s!"mstore address is not statically the address {C.L.addr r i} of {r}[{i}]"
  | .copyCd dst r i src w =>
      if !(dst.ok C.L S && src.ok C.L S) then fail (if !dst.ok C.L S then dst.why C.L S else
          src.why C.L S)
      else if !(decide (i + w ≤ (C.L.region r).words) && !C.L.isRom r) then fail
          s!"calldatacopy: {r}[{i}..+{w}] outside its region, or read-only"
      else if dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) then
        .ok ⟨some { S with D := S.D.write C.L r i w }, none⟩
      else fail s!"calldatacopy destination is not statically the address of {r}[{i}]"
  | .copyM dst r i src r' i' w =>
      if !(dst.ok C.L S && src.ok C.L S) then fail (if !dst.ok C.L S then dst.why C.L S else
          src.why C.L S)
      else if !(decide (i + w ≤ (C.L.region r).words ∧ i' + w ≤ (C.L.region r').words) &&
          !C.L.isRom r) then
        fail s!"mcopy: a range outside its region, or the destination read-only"
      else if !(List.range w).all (fun k => S.D.has C.L r' (i' + k)) then
        fail s!"mcopy: source {r'}[{i'}..+{w}] not meaningful"
      else if dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)) ∧
          src.stat S.K = some (BitVec.ofNat 256 (C.L.addr r' i')) then
        .ok ⟨some { S with D := S.D.write C.L r i w }, none⟩
      else fail s!"mcopy addresses are not statically those of {r}[{i}] and {r'}[{i'}]"
  | .revert0 => .ok ⟨none, none⟩
  | .block b => bindE (checkL C fs S 0 b) (exitBlock S.ns)
  | .ifNZ c b =>
      if !c.ok C.L S then fail (c.why C.L S)
      else match c.stat S.K with
        | some v => if v ≠ 0 then bindE (checkL C fs (bodyS S c) 0 b) (exitBlock S.ns)
            else .ok ⟨some (skipS S c), none⟩
        | none => bindE (checkL C fs (bodyS S c) 0 b) fun Rb => bindE (exitBlock S.ns Rb) fun Rb' =>
            bindE (joinO C.L (some (skipS S c)) Rb'.nx) fun nx => .ok ⟨nx, Rb'.lv⟩
  | .forN n init c post body =>
      if !(List.range n).all (fun i => stmtsBeq (emitL (body i)) (emitL (body 0)) &&
          stmtsBeq (emitL (post i)) (emitL (post 0))) then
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
          else if !(decide (args.length = sig.params.length) && decide (sig.params ++
              sig.rets).Nodup && (sig.params ++ sig.rets ++ rets).all C.L.varFree) then
            fail s!"call of {f}: arity or parameter names"
          else if !stmtsBeq (emitL inst) sig.body then
            fail s!"call of {f}: the annotated instance does not erase to the helper's body"
          else
            let Sf := fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean (paramFlags S sig.params
                args)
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
                  .ok ⟨some
                    { ns := rets ++ S.ns,
                      K := known (rets.zip rk) ++ S.K.filter (fun p => decide (p.1 ∉ rets)),
                      D := Sr.D, clean := callClean inst S Sr,
                      flags := callFlags inst S Sr rets sig.rets }, none⟩
                else fail s!"let … := {f}(…): result names"
              else if rets = [] then
                if sig.rets = [] then
                  .ok ⟨some
                    { ns := S.ns, K := S.K, D := Sr.D, clean := callClean inst S Sr,
                      flags := callFlags inst S Sr [] [] }, none⟩
                else fail s!"{f}(…) as a statement returns values"
              else if decide (rets.length = sig.rets.length) && decide rets.Nodup &&
                  rets.all (fun x => decide (x ∈ S.ns)) then
                .ok ⟨some
                  { ns := S.ns, K := ksetMany S.K rets rk, D := Sr.D, clean := callClean inst S Sr,
                    flags := callFlags inst S Sr rets sig.rets }, none⟩
              else fail s!"… := {f}(…): result names"
  | .withCall decl x h e f args inst =>
      match C.F.lookup f with
      | none => fail s!"call of {f}: not in the helper table"
      | some sig =>
          if !args.all (AExpr.ok C.L S) then fail s!"call of {f}: an argument fails the check"
          else if !(decide (args.length = sig.params.length) && decide (sig.rets.length = 1) &&
              decide (sig.params ++ sig.rets).Nodup &&
              (sig.params ++ sig.rets).all C.L.varFree) then
            fail s!"call of {f} in an expression: arity or parameter names"
          else if !stmtsBeq (emitL inst) sig.body then
            fail s!"call of {f}: the annotated instance does not erase to the helper's body"
          else if !pureOk C.L (fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean
              (paramFlags S sig.params args)) inst then
            fail s!"call of {f} in an expression: the helper is not a list of lets"
          else if !(decide (h ∉ S.ns) && C.L.varFree h && e.ok C.L { S with ns := h :: S.ns }) then
            fail s!"call of {f}: the expression around it: {whyOf (aroundChk C.L S h e)}"
          else if !C.L.varFree x then fail s!"{x} := …: the key's address variable"
          else if decl then
            if x ∉ S.ns then
              .ok ⟨some { ns := x :: S.ns, K := kset S.K x none, D := S.D, clean := S.clean,
                          flags := setFlag S x false }, none⟩
            else fail s!"let {x}: name already in scope"
          else if x ∈ S.ns then
            .ok ⟨some { ns := S.ns, K := kset S.K x none, D := S.D, clean := S.clean,
                        flags := setFlag S x false }, none⟩
          else fail s!"{x} := …: name not in scope"
  | .leave =>
      match fs with
      | none => fail "leave outside a function"
      | some fns =>
          if S.ns.drop (S.ns.length - fns.length) = fns then
            .ok ⟨none, some
              { ns := fns, K := S.K.filter (fun p => decide (p.1 ∈ fns)), D := S.D,
                clean := S.clean, flags := S.flags.filter (fun y => decide (y ∈ fns)) }⟩
          else fail "leave: function scope not a suffix"
  | .callRevert _ io =>
      if ioOk C.L S io then .ok ⟨some { S with D := io.after C.L S.D }, none⟩
      else fail (ioWhy C.L S io)
  | .callFlag _ x io =>
      if !S.clean then fail
          s!"{x} := staticcall: a call is made while an earlier failure is untested"
      else if !(decide (x ∈ S.ns) && C.L.varFree x) then
        fail s!"{x} := staticcall: name not in scope, or the key's address variable"
      else if ioOk C.L S io then
        .ok ⟨some { ns := S.ns, K := kset S.K x none, D := io.after C.L S.D, clean := false,
                    flags := [x] }, none⟩
      else fail (ioWhy C.L S io)
  | .ret a r i =>
      if !S.clean then fail "return while an earlier failure is untested"
      else if a.ok C.L S && decide (a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i))) &&
          slotOk C.L r i && S.D.has C.L r i then .ok ⟨none, none⟩
      else fail s!"return: address not statically that of {r}[{i}], or the slot not meaningful"
  | .switch e n key arm =>
      if !e.ok C.L S then fail (e.why C.L S)
      else match e.stat S.K with
        | some v => bindE (checkL C fs S 0 (arm (selSw n key v))) (exitBlock S.ns)
        | none => fail "switch: the value is not known at check time"
  | .codeCopy a dst w =>
      match C.L.rom with
      | none => fail "extcodecopy: the layout has no read-only region"
      | some ro =>
          if a.ok C.L S && dst.ok C.L S && decide (a = .var ro.var) &&
              decide (dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr ro.name 0))) &&
              decide (w = (C.L.region ro.name).words) && decide (ro.arr.size = 32 * w) &&
              !C.L.isTab ro.name then
            .ok ⟨some { S with D := S.D.write C.L ro.name 0 w }, none⟩
          else fail "extcodecopy: not the key load into the whole read-only region"
  | .pop e => if e.ok C.L S then .ok ⟨some S, none⟩ else fail (e.why C.L S)
/-- **The check of a list**, from index `k`. Code after a statement that never ends normally is dead
    and not checked. -/
def checkL (C : Ctx) (fs : Option (List String)) (S : SState) (k : Nat) :
    List ACode → Except CErr CRes
  | [] => .ok ⟨some S, none⟩
  | c :: cs => bindE (atE k (c.check C fs S)) fun R1 =>
      match R1.nx with
      | none => .ok ⟨none, R1.lv⟩
      | some S1 => bindE (checkL C fs S1 (k + 1) cs) fun R2 =>
          bindE (joinO C.L R1.lv R2.lv) fun lv => .ok ⟨R2.nx, lv⟩
end

/-- The check accepted (a Boolean, so a closed instance is decided by evaluation). -/
def accepts : Except CErr CRes → Bool
  | .ok _ => true
  | .error _ => false

end Midfall.Ir
