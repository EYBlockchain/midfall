import Proto.Code.Run
import Proto.Kernel.Straight
import Proto.Code.World

/-!
# Proto.Code.Expr: annotated expressions, the static state, and the expression lemma

## Purpose
The expression layer of the annotated-code kernel: operators as tables, annotated expressions
`AExpr` (Yul plus, at each `mload`, the name of the slot the address must be), their erasure to
Yul, their meaning (which never looks at an address), their static value, the static state of the
checker (`SState`, with the symbolic slot set `DSet`), and the ONE lemma that every checked
expression evaluates to its meaning, at any external world.

## Main definitions
* `Op1`, `Op2`, `Op3`: operator tables (Yul name and evaluation; one line per operator).
* `AExpr`, `AExpr.toYul` (erasure), `AExpr.eval` (meaning), `AExpr.stat` (static value),
  `AExpr.ok` (the check), `AExpr.why` (the diagnostic message of a failed check).
* `DSet`: the slots whose memory word equals the store's value, as "every slot not overlapped by a
  killed byte interval, plus the listed ones". `DSet.all` is every slot.
* `SState`: names in scope, known values `K`, meaningful slots `D`. `DInv`: memory holds the store
  on `D`.

## Main statements
* `Op1.step`, `Op2.step`, `Op3.step`: one lemma per arity, `cases o <;> rfl`.
* `AExpr.stat_sound`: a static value is the value.
* `AExpr.eok`: a checked expression has exactly its meaning as value (`EOk`), for every call
  relation and gas oracle.
* `DInv.write`, `DInv.join_left/right`: the slot-set algebra; memory lemmas for `calldatacopy`
  and `mcopy` (`loadWord_copyInto`, `loadWord_copyWithin`).

## Proof strategy
`AExpr.eok`: structural induction; each constructor is `EOk.builtin` of `Proto.Code.Run` with the
operator's step lemma. The address of a `load` is the slot's because its static value is
(`stat_sound`), and the memory word is the store's because the slot is in `D`.

## Assumptions
None.

## References
SPEC §5.1–§5.3 (layout, store, representation), §5.7; round 1's `Proto.Kernel.Expr` (whose
`WExpr` this replaces).
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-! ### Operator tables -/

/-- Unary operators. -/
inductive Op1
  /-- `iszero` -/ | iszero
  /-- `not` -/ | not
  deriving DecidableEq, Repr

/-- Binary operators. -/
inductive Op2
  /-- `add` -/ | add
  /-- `sub` -/ | sub
  /-- `mul` -/ | mul
  /-- `div` -/ | div
  /-- `mod` -/ | mod
  /-- `exp` -/ | exp
  /-- `lt` -/ | lt
  /-- `gt` -/ | gt
  /-- `slt` -/ | slt
  /-- `sgt` -/ | sgt
  /-- `eq` -/ | eq
  /-- `and` -/ | and
  /-- `or` -/ | or
  /-- `xor` -/ | xor
  /-- `shl` -/ | shl
  /-- `shr` -/ | shr
  /-- `sar` -/ | sar
  /-- `byte` -/ | byte
  /-- `signextend` -/ | signextend
  deriving DecidableEq, Repr

/-- Ternary operators. -/
inductive Op3
  /-- `addmod` -/ | addmod
  /-- `mulmod` -/ | mulmod
  deriving DecidableEq, Repr

/-- Yul built-in of a unary operator. -/
def Op1.yul : Op1 → EVM.Op
  | .iszero => .iszero | .not => .not

/-- Meaning of a unary operator (exactly the vendored `stepOp`'s function). -/
def Op1.eval : Op1 → U256 → U256
  | .iszero => fun a => b2w (a = 0)
  | .not => fun a => ~~~a

/-- Yul built-in of a binary operator. -/
def Op2.yul : Op2 → EVM.Op
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .exp => .exp
  | .lt => .lt | .gt => .gt | .slt => .slt | .sgt => .sgt | .eq => .eq | .and => .and
  | .or => .or | .xor => .xor | .shl => .shl | .shr => .shr | .sar => .sar | .byte => .byte
  | .signextend => .signextend

/-- Meaning of a binary operator (exactly the vendored `stepOp`'s function). -/
def Op2.eval : Op2 → U256 → U256 → U256
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => fun a b => if b = 0 then 0 else a / b
  | .mod => fun a b => if b = 0 then 0 else a % b
  | .exp => fun a b => BitVec.ofNat 256 (a.toNat ^ b.toNat)
  | .lt => fun a b => b2w (a.ult b)
  | .gt => fun a b => b2w (b.ult a)
  | .slt => fun a b => b2w (a.slt b)
  | .sgt => fun a b => b2w (b.slt a)
  | .eq => fun a b => b2w (a = b)
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)
  | .shl => fun shift val => val <<< shift.toNat
  | .shr => fun shift val => val >>> shift.toNat
  | .sar => fun shift val => BitVec.sshiftRight val shift.toNat
  | .byte => fun i x => if 32 ≤ i.toNat then 0 else (x >>> (248 - 8 * i.toNat)) &&& 0xff
  | .signextend => signExtend

/-- Yul built-in of a ternary operator. -/
def Op3.yul : Op3 → EVM.Op
  | .addmod => .addmod | .mulmod => .mulmod

/-- Meaning of a ternary operator (exactly the vendored `stepOp`'s function). -/
def Op3.eval : Op3 → U256 → U256 → U256 → U256
  | .addmod => fun a b n => if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)
  | .mulmod => fun a b n => if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)

/-- Unary operators are local and step as their meaning. -/
theorem Op1.step (o : Op1) (a : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a] st = some (.ok [o.eval a] st) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Binary operators are local and step as their meaning. -/
theorem Op2.step (o : Op2) (a b : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a, b] st = some (.ok [o.eval a b] st) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Ternary operators are local and step as their meaning. -/
theorem Op3.step (o : Op3) (a b n : U256) (st : EvmState) :
    isLocal o.yul = true ∧ stepOp o.yul [a, b, n] st = some (.ok [o.eval a b n] st) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-! ### Annotated expressions -/

/-- Annotated pure expressions. -/
inductive AExpr
  /-- A number literal. -/
  | lit (c : Nat)
  /-- A bound Yul variable. -/
  | var (x : String)
  /-- `mload(a)`; the annotation says `a` is statically the address of slot `r[i]`. -/
  | load (a : AExpr) (r : RegionName) (i : Nat)
  /-- `calldataload(a)`. -/
  | cd (a : AExpr)
  /-- A unary operator. -/
  | op1 (o : Op1) (a : AExpr)
  /-- A binary operator. -/
  | op2 (o : Op2) (a b : AExpr)
  /-- A ternary operator. -/
  | op3 (o : Op3) (a b n : AExpr)
  /-- `keccak256(a, n)` over the whole words `r[i] … r[i+w-1]`; the annotation says `a` is
      statically the address of `r[i]` and `n` statically `32 * w`. -/
  | keccak (a n : AExpr) (r : RegionName) (i w : Nat)
  deriving DecidableEq, Repr

/-- **Erasure** to Yul: drop the annotations. -/
def AExpr.toYul : AExpr → Expr EVM.Op
  | .lit c => .lit (.number c)
  | .var x => .var x
  | .load a _ _ => .builtin .mload [a.toYul]
  | .cd a => .builtin .calldataload [a.toYul]
  | .op1 o a => .builtin o.yul [a.toYul]
  | .op2 o a b => .builtin o.yul [a.toYul, b.toYul]
  | .op3 o a b n => .builtin o.yul [a.toYul, b.toYul, n.toYul]
  | .keccak a n _ _ _ => .builtin .keccak256 [a.toYul, n.toYul]

/-- **Meaning** on the call environment, variables and store. A `load` reads the slot its
    annotation names; the address expression is not looked at. An unbound variable reads 0
    (`ok` excludes it). `keccak256` hashes the bytes of the named words with the call
    environment's hash function `env.keccakOf` (the vendored semantics' hash parameter: an
    `ExecEnv` field whose default is the opaque `keccakBytes`). -/
def AExpr.eval (env : ExecEnv) (V : List (String × U256)) (σ : Store) : AExpr → U256
  | .lit c => BitVec.ofNat 256 c
  | .var x => (look V x).getD 0
  | .load _ r i => σ (.mem r i)
  | .cd a => wordFrom env.calldata (a.eval env V σ).toNat
  | .op1 o a => o.eval (a.eval env V σ)
  | .op2 o a b => o.eval (a.eval env V σ) (b.eval env V σ)
  | .op3 o a b n => o.eval (a.eval env V σ) (b.eval env V σ) (n.eval env V σ)
  | .keccak _ _ r i w => env.keccakOf (Bytes.wordsBytes (fun j => σ (.mem r (i + j))) w)

/-- **Static value** under the known variable values `K` (constant folding). -/
def AExpr.stat (K : List (String × U256)) : AExpr → Option U256
  | .lit c => some (BitVec.ofNat 256 c)
  | .var x => look K x
  | .op1 o a => match a.stat K with
      | some u => some (o.eval u)
      | none => none
  | .op2 o a b => match a.stat K, b.stat K with
      | some u, some w => some (o.eval u w)
      | _, _ => none
  | .op3 o a b n => match a.stat K, b.stat K, n.stat K with
      | some u, some w, some m => some (o.eval u w m)
      | _, _, _ => none
  | _ => none

/-- Known values `K` are true of `V` (round 1's `KOk`). -/
theorem AExpr.stat_sound {K V : List (String × U256)} (hK : KOk K V) (env : ExecEnv) (σ : Store) :
    ∀ (e : AExpr) (v : U256), e.stat K = some v → e.eval env V σ = v := by
  intro e
  induction e with
  | lit c => intro v h; cases h; rfl
  | var x => intro v h; simp only [AExpr.eval, hK x v h, Option.getD_some]
  | load => intro v h; cases h
  | cd => intro v h; cases h
  | keccak => intro v h; cases h
  | op1 o a iha =>
      intro v h
      simp only [AExpr.stat] at h
      split at h
      · cases h; rename_i u hu; simp only [AExpr.eval, iha u hu]
      · cases h
  | op2 o a b iha ihb =>
      intro v h
      simp only [AExpr.stat] at h
      split at h
      · cases h; rename_i u w hu hw; simp only [AExpr.eval, iha u hu, ihb w hw]
      · cases h
  | op3 o a b n iha ihb ihn =>
      intro v h
      simp only [AExpr.stat] at h
      split at h
      · cases h; rename_i u w m hu hw hm; simp only [AExpr.eval, iha u hu, ihb w hw, ihn m hm]
      · cases h

/-! ### The meaningful slots `D` -/

/-- A set of slots: those whose 32 bytes miss every `killed` interval, plus those in `added`.
    `⟨[], []⟩` is every slot. -/
structure DSet where
  /-- Byte intervals written since the start (`(start, length)`). -/
  killed : List (Nat × Nat)
  /-- Slots written since the start, with the value the store says. -/
  added  : List (RegionName × Nat)
  deriving DecidableEq, Repr

/-- Every slot. -/
def DSet.all : DSet := ⟨[], []⟩

/-- Slot `r[i]` is in the set. -/
def DSet.has (L : Layout) (D : DSet) (r : RegionName) (i : Nat) : Bool :=
  D.added.contains (r, i) || D.killed.all (ivDisjoint (L.addr r i, 32))

/-- After a write to the bytes `iv` that gives the slots `new` their store values. -/
def DSet.write (L : Layout) (D : DSet) (iv : Nat × Nat) (new : List (RegionName × Nat)) : DSet :=
  ⟨iv :: D.killed, new ++ D.added.filter (fun p => ivDisjoint (L.addr p.1 p.2, 32) iv)⟩

/-- The intersection (the slots meaningful on both paths). -/
def DSet.join (L : Layout) (D1 D2 : DSet) : DSet :=
  ⟨D1.killed ++ D2.killed,
   D1.added.filter (fun p => D2.has L p.1 p.2) ++ D2.added.filter (fun p => D1.has L p.1 p.2)⟩

/-- **Memory holds the store on `D`.** -/
def DInv (L : Layout) (D : DSet) (σ : Store) (mem : Nat → UInt8) : Prop :=
  ∀ r i, D.has L r i = true → loadWord mem (L.addr r i) = σ (.mem r i)

/-- The store read off memory: every slot holds the word at its address. -/
def Store.ofMem (L : Layout) (mem : Nat → UInt8) : Store := fun
  | .mem r i => loadWord mem (L.addr r i)
  | .var _ => 0

/-- **At the start, every slot is meaningful** for the store read off memory. -/
theorem DInv.start (L : Layout) (mem : Nat → UInt8) : DInv L DSet.all (Store.ofMem L mem) mem :=
  fun _ _ _ => rfl

/-- A slot in the join is in the left set. -/
theorem DSet.has_join_left {L : Layout} {D1 D2 : DSet} {r : RegionName} {i : Nat}
    (h : (D1.join L D2).has L r i = true) : D1.has L r i = true := by
  simp only [DSet.has, DSet.join, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.mem_append, List.mem_filter, List.all_append, Bool.and_eq_true] at h ⊢
  rcases h with (⟨h, _⟩ | ⟨_, h⟩) | ⟨h, _⟩
  · exact Or.inl h
  · simpa [DSet.has] using h
  · exact Or.inr h

/-- A slot in the join is in the right set. -/
theorem DSet.has_join_right {L : Layout} {D1 D2 : DSet} {r : RegionName} {i : Nat}
    (h : (D1.join L D2).has L r i = true) : D2.has L r i = true := by
  simp only [DSet.has, DSet.join, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.mem_append, List.mem_filter, List.all_append, Bool.and_eq_true] at h ⊢
  rcases h with (⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩
  · simpa [DSet.has] using h
  · exact Or.inl h
  · exact Or.inr h

/-- `DInv` survives joining with any set, on the left. -/
theorem DInv.join_left {L : Layout} {D1 D2 : DSet} {σ : Store} {m : Nat → UInt8}
    (h : DInv L D1 σ m) : DInv L (D1.join L D2) σ m := fun r i hi => h r i (DSet.has_join_left hi)

/-- `DInv` survives joining with any set, on the right. -/
theorem DInv.join_right {L : Layout} {D1 D2 : DSet} {σ : Store} {m : Nat → UInt8}
    (h : DInv L D2 σ m) : DInv L (D1.join L D2) σ m := fun r i hi => h r i (DSet.has_join_right hi)

/-- A word outside a byte interval does not see a change inside it. -/
theorem loadWord_frame {m m' : Nat → UInt8} {iv : Nat × Nat} {q : Nat}
    (hout : ∀ a, ¬ (iv.1 ≤ a ∧ a < iv.1 + iv.2) → m' a = m a)
    (hd : ivDisjoint (q, 32) iv = true) : loadWord m' q = loadWord m q := by
  refine Word.loadWord_congr _ _ _ (fun k hk => hout _ ?_)
  simp only [ivDisjoint, Bool.or_eq_true, decide_eq_true_eq] at hd
  omega

/-- **`DInv` after a write.** Memory changed only inside `iv`; the new slots read back as the new
    store says; every other slot keeps its store value. Then memory holds the new store on
    `D.write L iv new`. -/
theorem DInv.write {L : Layout} {D : DSet} {σ σ' : Store} {m m' : Nat → UInt8} {iv : Nat × Nat}
    {new : List (RegionName × Nat)} (h : DInv L D σ m)
    (hout : ∀ a, ¬ (iv.1 ≤ a ∧ a < iv.1 + iv.2) → m' a = m a)
    (hnew : ∀ p ∈ new, loadWord m' (L.addr p.1 p.2) = σ' (.mem p.1 p.2))
    (hkeep : ∀ r i, (r, i) ∉ new → σ' (.mem r i) = σ (.mem r i)) :
    DInv L (D.write L iv new) σ' m' := by
  -- Strategy: a slot of `new` reads back directly; any other slot of the new set was in `D` with
  -- bytes disjoint from `iv`, so its word and its store value are unchanged.
  intro r i hi
  by_cases hn : (r, i) ∈ new
  · have h1 := hnew (r, i) hn
    dsimp only at h1
    exact h1
  · rw [hkeep r i hn]
    simp only [DSet.has, DSet.write, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      List.mem_append, List.mem_filter, List.all_cons, Bool.and_eq_true] at hi
    have hdis : ivDisjoint (L.addr r i, 32) iv = true ∧ D.has L r i = true := by
      rcases hi with (h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact absurd h1 hn
      · exact ⟨h2, by simp [DSet.has, h1]⟩
      · exact ⟨h1, by simp [DSet.has, h2]⟩
    rw [loadWord_frame hout hdis.1]
    exact h r i hdis.2

/-! ### Static state -/

/-- **Static state of the check**: names in scope (innermost first), variable values known at
    check time, meaningful slots. -/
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

/-- **The expression check**: every variable read is in scope; every `load` has its address
    statically equal to its annotated slot's address, the slot valid and meaningful. -/
def AExpr.ok (L : Layout) (S : SState) : AExpr → Bool
  | .lit _ => true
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

/-- Why an expression fails the check (diagnostics only; no proof depends on it). -/
def AExpr.why (L : Layout) (S : SState) : AExpr → String
  | .var x => s!"variable {x} not in scope"
  | .load a r i =>
      if !a.ok L S then a.why L S
      else match a.stat S.K with
        | none => s!"mload address for {r}[{i}] not known at check time"
        | some v =>
            if v ≠ BitVec.ofNat 256 (L.addr r i) then
              s!"mload address {v.toNat} is not the address {L.addr r i} of {r}[{i}]"
            else if !slotOk L r i then s!"slot {r}[{i}] outside its region"
            else s!"slot {r}[{i}] read but not meaningful (overwritten since)"
  | .cd a | .op1 _ a => a.why L S
  | .op2 _ a b => if !a.ok L S then a.why L S else b.why L S
  | .op3 _ a b n => if !a.ok L S then a.why L S else if !b.ok L S then b.why L S else n.why L S
  | .keccak a n r i w =>
      if !a.ok L S then a.why L S else if !n.ok L S then n.why L S
      else if a.stat S.K ≠ some (BitVec.ofNat 256 (L.addr r i)) then
        s!"keccak256 address is not statically the address of {r}[{i}]"
      else if n.stat S.K ≠ some (BitVec.ofNat 256 (32 * w)) then
        s!"keccak256 length is not statically {32 * w}"
      else if !decide (i + w ≤ (L.region r).words) then s!"keccak256: {r}[{i}..+{w}] outside its region"
      else s!"keccak256: a word of {r}[{i}..+{w}] not meaningful"
  | .lit _ => "?"

/-- `Layout.addr` of a later word of the same region. -/
theorem Layout.addr_add (L : Layout) (r : RegionName) (i k : Nat) :
    L.addr r (i + k) = L.addr r i + 32 * k := by
  simp only [Layout.addr]; omega

/-- **One lemma for every expression.** Reading guide:
    * Statement: for every call relation `c` and gas oracle `g`, a checked expression evaluates,
      from every state `Same` as `st0`, to exactly its meaning `e.eval st0.env V σ`.
    * Hypotheses: `hns` (every name in scope is bound, else `var` is stuck); `hK` (the known
      values are true, needed for the address of `load`); `hD` (memory holds `σ` on `D`, needed for
      the value of `load`).
    * Does not say: anything about an expression that fails `ok`.
    * Used in: every statement case of `Proto.Code.Sound`. -/
theorem AExpr.eok {c : ExternalCalls} {g : ExternalGas} (L : Layout) (funs : FunEnv (DG c g))
    (S : SState) (V : List (String × U256)) (σ : Store) (st0 : EvmState)
    (hns : ∀ x ∈ S.ns, ∃ v, look V x = some v) (hK : KOk S.K V)
    (hD : DInv L S.D σ st0.memory) :
    ∀ e : AExpr, e.ok L S = true → EOk funs V st0 e.toYul (e.eval st0.env V σ) := by
  -- Strategy: induction on `e`; each built-in is `EOk.builtin` with its step lemma; the
  -- environment and memory of a state `Same` as `st0` are `st0`'s.
  intro e
  induction e with
  | lit c => intro _; exact EOk.lit funs V st0 c
  | var x =>
      intro h
      obtain ⟨v, hv⟩ := hns x (by simpa [AExpr.ok] using h)
      simp only [AExpr.toYul, AExpr.eval, hv, Option.getD_some]
      exact EOk.var funs st0 hv
  | load a r i iha =>
      intro h
      simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨ha, hs⟩, hv⟩, hd⟩ := h
      have hvi : i < (L.region r).words := by simpa [slotOk] using hv
      have hlt := L.addr_lt hvi
      have hval := AExpr.stat_sound hK st0.env σ a _ hs
      have ea := iha ha
      rw [hval] at ea
      refine EOk.builtin (AOk.cons ea (AOk.nil funs V st0)) (fun st hst =>
        ⟨touchMemory st (BitVec.ofNat 256 (L.addr r i)).toNat 32, fun r' => ?_, ?_⟩)
      · rw [builtin_local rfl]
        show some _ = some r' ↔ _
        rw [toNat_ofNat_small (by omega), hst.1, hD r i hd]
        exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
      · exact hst.trans (same_touch _ _ _)
  | cd a iha =>
      intro h
      refine EOk.builtin (AOk.cons (iha h) (AOk.nil funs V st0)) (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [hst.2.1]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | op1 o a iha =>
      intro h
      refine EOk.builtin (AOk.cons (iha h) (AOk.nil funs V st0)) (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local (o.step (a.eval st0.env V σ) st).1, (o.step (a.eval st0.env V σ) st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | op2 o a b iha ihb =>
      intro h
      simp only [AExpr.ok, Bool.and_eq_true] at h
      refine EOk.builtin (AOk.cons (iha h.1) (AOk.cons (ihb h.2) (AOk.nil funs V st0)))
        (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local (o.step (a.eval st0.env V σ) (b.eval st0.env V σ) st).1,
        (o.step (a.eval st0.env V σ) (b.eval st0.env V σ) st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | op3 o a b n iha ihb ihn =>
      intro h
      simp only [AExpr.ok, Bool.and_eq_true] at h
      refine EOk.builtin (AOk.cons (iha h.1.1) (AOk.cons (ihb h.1.2) (AOk.cons (ihn h.2)
        (AOk.nil funs V st0)))) (fun st hst => ⟨st, fun r' => ?_, hst⟩)
      rw [builtin_local (o.step (a.eval st0.env V σ) (b.eval st0.env V σ) (n.eval st0.env V σ) st).1,
        (o.step (a.eval st0.env V σ) (b.eval st0.env V σ) (n.eval st0.env V σ) st).2]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩
  | keccak a n r i w iha ihn =>
      intro h
      simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at h
      obtain ⟨⟨⟨⟨⟨ha, hn⟩, hsa⟩, hsn⟩, hw⟩, hd⟩ := h
      have hb := L.bounded r
      have hva := AExpr.stat_sound hK st0.env σ a _ hsa
      have hvn := AExpr.stat_sound hK st0.env σ n _ hsn
      have ea := iha ha
      rw [hva] at ea
      have en := ihn hn
      rw [hvn] at en
      have h1 : (BitVec.ofNat 256 (L.addr r i)).toNat = L.addr r i :=
        toNat_ofNat_small (by simp only [Layout.addr] at *; omega)
      have h2 : (BitVec.ofNat 256 (32 * w)).toNat = 32 * w := toNat_ofNat_small (by omega)
      refine EOk.builtin (AOk.cons ea (AOk.cons en (AOk.nil funs V st0))) (fun st hst =>
        ⟨touchMemory st (BitVec.ofNat 256 (L.addr r i)).toNat (BitVec.ofNat 256 (32 * w)).toNat,
          fun r' => ?_, hst.trans (same_touch _ _ _)⟩)
      rw [builtin_local rfl]
      show some _ = some r' ↔ _
      rw [h1, h2, hst.1, hst.2.1, Bytes.readBytes_words _ _ (fun j => σ (.mem r (i + j))) w
        (fun j hj => by rw [← Layout.addr_add]; exact hD r (i + j) (hd j hj))]
      exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- An argument list of checked expressions has exactly the list of their meanings. -/
theorem AExpr.aok {c : ExternalCalls} {g : ExternalGas} (L : Layout) (funs : FunEnv (DG c g))
    (S : SState) (V : List (String × U256)) (σ : Store) (st0 : EvmState)
    (hns : ∀ x ∈ S.ns, ∃ v, look V x = some v) (hK : KOk S.K V)
    (hD : DInv L S.D σ st0.memory) :
    ∀ es : List AExpr, es.all (AExpr.ok L S) = true →
      AOk funs V st0 (es.map AExpr.toYul) (es.map (AExpr.eval st0.env V σ)) := by
  intro es
  induction es with
  | nil => intro _; exact AOk.nil funs V st0
  | cons e es ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact AOk.cons (AExpr.eok L funs S V σ st0 hns hK hD e h.1) (ih h.2)

/-! ### Memory words after the copy built-ins -/

/-- The word at `dst + 32k` after `calldatacopy(dst, src, n)` is the calldata word at `src + 32k`,
    when the word lies inside the copied range. -/
theorem loadWord_copyInto (mem : Nat → UInt8) (dst src n k : Nat) (dat : List UInt8)
    (hk : 32 * k + 32 ≤ n) :
    loadWord (copyInto mem dst src n dat) (dst + 32 * k) = wordFrom dat (src + 32 * k) := by
  unfold loadWord wordFrom
  refine Word.foldl_congr _ _ _ (fun j hj acc => ?_) _
  have : j < 32 := List.mem_range.mp hj
  have hc : dst ≤ dst + 32 * k + j ∧ dst + 32 * k + j < dst + n := by omega
  simp only [copyInto, Nat.add_assoc, if_pos (show dst ≤ dst + (32 * k + j) ∧
    dst + (32 * k + j) < dst + n by omega)]
  rw [show src + (dst + (32 * k + j) - dst) = src + 32 * k + j by omega, Nat.add_assoc]

/-- The word at `dst + 32k` after `mcopy(dst, src, n)` is the old word at `src + 32k`. -/
theorem loadWord_copyWithin (mem : Nat → UInt8) (dst src n k : Nat) (hk : 32 * k + 32 ≤ n) :
    loadWord (copyWithin mem dst src n) (dst + 32 * k) = loadWord mem (src + 32 * k) := by
  unfold loadWord
  refine Word.foldl_congr _ _ _ (fun j hj acc => ?_) _
  have : j < 32 := List.mem_range.mp hj
  simp only [copyWithin, Nat.add_assoc, if_pos (show dst ≤ dst + (32 * k + j) ∧
    dst + (32 * k + j) < dst + n by omega)]
  rw [show src + (dst + (32 * k + j) - dst) = src + (32 * k + j) by omega]

end Proto.AC
