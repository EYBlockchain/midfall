import YulSemantics

/-!
# Midfall.Ir.Layout: regions, slots, stores, variable lists, meaningful slots

## Purpose
The vocabulary every other file of the code type is written in. Memory is cut into named regions of
32-byte words; the abstract state the meaning works on (the *store*) holds one word per slot; Yul
variables are an association list, innermost binding first, exactly as the vendored semantics keeps
them. The check's *meaningful-slot set* `DSet` (the slots whose memory word currently equals the
store) is defined here with the operations the check uses, and read through one function, `has`.
It is a list of written byte intervals, each with the region whose slots it holds, or none.

## Main definitions
* `RegionName`, `Region`, `Layout`, `Layout.addr`: where each region lives (a region's name is a
  constructor, printed by `RegionName.toString`). `Layout.ofRegions`: a layout from a table of
  regions.
* `Rom`, `Rom.bytes`, `Rom.wordAt`: the read-only region and its payload (an array, with a list
  view for statements). `Layout.isRom`, `Layout.varFree`, `Layout.RomNamed`: what the code may not
  write or assign because of it.
* `Layout.InFootprint`: the bytes of the layout, those of the valid words of its regions.
* `Slot`, `Store`, `Store.set`: the abstract state. `Store.ofMem`: the store read off memory.
* `Vars`, `look`, `vset`, `kset`, `KOk`: variable lists, lookup, update, statically known values.
* `Bytes.wordBytes`, `Bytes.wordsBytes`, `Bytes.overlay`: words as the bytes a precompile sees.
* `DEntry`, `DSet`, `DSet.all`, `DSet.has`: the meaningful-slot set, a list of owned intervals.
* `DSet.write`, `DSet.join`, `DSet.kill`: after a run of writes, at a join, after killing bytes.
* `DEntry.cut`, `DSet.push`, `DSet.ins`, `DEntry.before`, `DEntry.common`, `DEntry.after`,
  `DSet.joinStep`, `DSet.joinL`: the list primitives the operations are made of.
* `DEntry.Bad`, `DSet.Bad`: a byte is *bad for* a region when some entry contains it and is not
  owned by that region.

## Main statements
* `Layout.addr_lt`, `Layout.addr_add`: address arithmetic.
* `Rom.wordAt_eq`: the constant-time read of the payload is the semantics' read of its list.
* `Layout.RomNamed.varFree`, `Layout.RomNamed.isRom`: names and regions spelled differently from
  the read-only region's are unaffected by it.
* `look_cons`, `look_vset_same`, `look_vset_ne`, `look_kset`, `kset_ok`: lookup after update.
* `DSet.has_iff`: a slot is meaningful exactly when none of its bytes is bad for its region.
* `DSet.bad_cut`, `DSet.bad_push`, `DSet.bad_ins`, `DEntry.bad_merge`, `DEntry.bad_split`,
  `DSet.bad_joinStep`, `DSet.bad_joinL`: what each primitive does to the bad bytes, for any list
  (sorted or not).
* `DSet.has_all`, `DSet.has_write`, `DSet.has_join`, `DSet.has_kill`: the closed forms (exact
  equations); every proof outside this file goes through them (and the corollaries
  `has_join_left`, `has_join_right`).
* `DSet.has_write_iff`, `DSet.has_join_iff`, `DSet.has_kill_iff`: the same, as propositions over
  slot indices and region bases. A slot-set goal is closed by rewriting with them, unfolding
  `Layout.addr`, and `grind` (linear arithmetic with case splits; SPEC §5.8).

## Proof strategy
Induction on lists. For `DSet`, every operation is described by what it does to the bad bytes
(cutting removes a byte range; inserting adds an entry's bad bytes; merging two entries of one
owner and splitting an overlap of two owners change no byte's status), and `has_iff` turns that
into the closed forms by linear arithmetic (`omega`) on the slot's 32 bytes.

## Assumptions
`Layout.bounded`: every region ends below `2^32`, so a word address survives the round trip through
a 256-bit word and `mload`'s range check.

## References
SPEC §5.1 (layout and store), §5.2 (why the layout is not injective), §5.5 (the meaningful-slot
set, its owned-interval design), §18.5 (why the two lists of rounds 3 and 4 were replaced: a
join could double them). Transcribed from prototype round 1 (`Proto/Mem/Basic.lean`,
`Proto/Kernel/Expr.lean`, `Proto/Kernel/Straight.lean`) and round 2 (`Proto/Call/Bytes.lean`); the
meaningful-slot set is new (PLAN §3 decision 24).
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

/-! ### Regions, layout, store -/

/-- **The name of a memory region.** One constructor per region of the main block
    (`Midfall.Ir.MainMap.table`, in that order; the addresses are those of the Solidity constants
    that the Rust generator prints, `lowering/layout/memory.rs`), then the names that the block
    builders take by default, then one constructor for the examples. A name is only a name: where
    its region lives is the layout's business (`Layout.region`), and two names may share bytes.
    A misspelled name is a type error, not a failed check. -/
inductive RegionName
  /-- From `CHALLENGE_MPTR`, the word after the key's payload, up to `SELECTOR_ACC_MPTR`: every
      word that outlives the block that writes it (challenges, commitments, evaluations, Lagrange
      values, the quotient's value, the opening's points and power tables). -/
  | data
  /-- From `VK_MPTR`: the verifying key's payload, copied from the key contract; the read-only
      region (`Layout.rom`). -/
  | vk
  /-- From `SELECTOR_ACC_MPTR`: the selector buckets, written by the quotient, read by the
      opening. -/
  | sel
  /-- The quotient interpreter's accumulator, the word after the buckets. -/
  | numer
  /-- The quotient interpreter's powers of `y`. -/
  | spow
  /-- The quotient interpreter's stack. -/
  | stack
  /-- From `SELECTOR_ACC_MPTR` (`BATCH_INV_SCRATCH_MPTR`): the scratch of `batch_invert` in the
      Lagrange block, before the buckets are used. -/
  | inv
  /-- From the interpreter's accumulator on: the frame of the opening's last multi-scalar
      multiplication, once the interpreter is done. -/
  | msm
  /-- From `TRANSCRIPT_MPTR`: the transcript buffer that is hashed for the challenges. -/
  | tr
  /-- From `TRANSCRIPT_MPTR`: the accumulator's decoding. -/
  | acc
  /-- From `TRANSCRIPT_MPTR`: the opening's two-point sums. -/
  | pcs
  /-- From `TRANSCRIPT_MPTR`: the accumulator's batching. -/
  | bat
  /-- From `TRANSCRIPT_MPTR`: the frame of `ec_pairing`. -/
  | pair
  /-- From `TRANSCRIPT_MPTR`: the returned word (`RETURN_MPTR`), and the shell's probes. -/
  | out
  /-- The six words of `scalar_inv`'s frame, just below the payload. -/
  | fr
  /-- The word at `0x40`, Solidity's free-memory pointer. -/
  | fmp
  /-- The fixed table of point set `s` (`Layout.tabs`, `Midfall.Ir.evalTab`), from the
      interpreter's accumulator on: the addresses of the evaluations that a loop of the opening
      reads. -/
  | ptr (s : Nat)
  /-- The advice commitments: the default of the advice loop (`Midfall.Ir.advLoopPC`), for
      the block alone. In the main block they are in `data`. -/
  | adv
  /-- The evaluations read from the proof: the default of the scalar loop
      (`Midfall.Ir.frLoopPC`), for the block alone. In the main block they are in `data`. -/
  | evals
  /-- A challenge: the default of the squeeze call site (`Midfall.Ir.sqCallPC`) and of its
      helper's entry (`Midfall.Ir.sqSig`), for the block alone. In the main block it is in
      `data`. -/
  | ch
  /-- The evaluation `f` of the opening: the default of `Midfall.Ir.x4BlockPC`, for the block
      alone. In the main block it is in `data`. -/
  | fEval
  /-- Any other name, for the examples and tests only (`Midfall/Examples/`, `test/`):
      `tools/gates.py` rejects it anywhere else. -/
  | ex (s : String)
  deriving DecidableEq, Repr

/-- The name as it was written when names were strings (`ptr3` for `ptr 3`): the check's error
    messages print it (`s!"{r}[{i}]"`), and read as they did. -/
def RegionName.toString : RegionName → String
  | .data => "data" | .vk => "vk" | .sel => "sel" | .numer => "numer" | .spow => "spow"
  | .stack => "stack" | .inv => "inv" | .msm => "msm" | .tr => "tr" | .acc => "acc"
  | .pcs => "pcs" | .bat => "bat" | .pair => "pair" | .out => "out" | .fr => "fr"
  | .fmp => "fmp" | .ptr s => s!"ptr{s}" | .adv => "adv" | .evals => "evals" | .ch => "ch"
  | .fEval => "fEval" | .ex s => s

instance : ToString RegionName := ⟨RegionName.toString⟩

/-- A memory region: `words` consecutive 32-byte words starting at byte address `base`. -/
structure Region where
  /-- Byte address of word 0. -/
  base  : Nat
  /-- Number of 32-byte words. -/
  words : Nat
  deriving DecidableEq, Repr

/-- A place the abstract state lives in. -/
inductive Slot
  /-- Word `i` of region `r`, at byte address `L.addr r i`. -/
  | mem (r : RegionName) (i : Nat)
  /-- A named cell outside memory. Only one is used: the failure ghost (`ghost`, SPEC §5.6). -/
  | var (x : String)
  deriving DecidableEq, Repr

/-- **The read-only region** (SPEC §7.1; PLAN §3 decision 47): the region the key load
    (`extcodecopy(vk, VK_MPTR, 0x01, n)`) fills, the variable that holds the key contract's
    address, and the payload the generator put there. Its words are known at generation: word `i`
    holds the bytes `32 i … 32 i + 31` of the payload (zero past the end). The payload is an array,
    so the check reads a byte in constant time (`Rom.wordAt`); statements use its list view
    (`Rom.bytes`). -/
structure Rom where
  /-- The region the payload is copied to. -/
  name  : RegionName
  /-- The variable holding the verifying-key contract's address (`vk`, bound outside the block
      by `loadimmutable`; its value is fixed at deployment, unknown to the generator). -/
  var   : String
  /-- The payload: the key contract's code from byte 1 on. -/
  arr   : Array UInt8
  deriving DecidableEq, Repr

/-- **The payload as a list**: the view every statement uses (the semantics' `byteFrom`,
    `wordFrom` and `extCodeOf` are about lists). The check never computes it. -/
def Rom.bytes (ro : Rom) : List UInt8 := ro.arr.toList

/-- **The 32-byte word at byte offset `p` of the payload**, zero-padded, read from the array: 32
    constant-time reads, whatever `p` is. Equal to `wordFrom ro.bytes p` (`Rom.wordAt_eq`), which
    would walk the list from its start for each byte. -/
def Rom.wordAt (ro : Rom) (p : Nat) : U256 :=
  (List.range 32).foldl
    (fun acc i => (acc <<< (8 : Nat)) ||| BitVec.ofNat 256 (ro.arr.getD (p + i) 0).toNat) 0

/-- The array read is the semantics' list read. Used where the proofs meet the check
    (`Midfall.Proofs.Yul.romOk_apply`). -/
theorem Rom.wordAt_eq (ro : Rom) (p : Nat) : ro.wordAt p = wordFrom ro.bytes p := by
  have h : ∀ i, ro.arr.getD i 0 = byteFrom ro.bytes i := fun i => by
    simp [byteFrom, Rom.bytes, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [Rom.wordAt, wordFrom, h]

/-- The array's size is the payload's length. -/
theorem Rom.size_eq (ro : Rom) : ro.arr.size = ro.bytes.length := by simp [Rom.bytes]

/-- A memory layout: where each region lives. Regions may overlap (SPEC §5.2); the check tracks
    which slots still hold their store value (`DSet`).

    `region` is a function, and the check calls it at every access. A builder must therefore
    compute sizes before it makes the layout, not inside `region`; `Layout.ofRegions` does so. -/
structure Layout where
  /-- The region of each name. Unused names map to anything (examples use `⟨0, 0⟩`). -/
  region  : RegionName → Region
  /-- Every region ends below `2^32`, so addresses survive `BitVec.ofNat 256` and `mload`'s range
      check. The real generator's memory is far below this bound. -/
  bounded : ∀ r, (region r).base + 32 * (region r).words < 2 ^ 32
  /-- The read-only region, if the code has one (SPEC §7.1). -/
  rom : Option Rom := none
  /-- **The fixed tables** (PLAN §3 decision 62): regions whose words the code writes itself, each
      word with one value known at generation. The deployed opening stages such tables: it stores
      the addresses of the evaluations it is about to read, then a loop reads an address and loads
      from it, `mload(mload(p))`. The check needs that address, so a table's word may only be
      stored with its value here (`AExpr.fits`), and a read of a stored word is then known
      (`tabOk`). Two tables may live at the same bytes under two names: writing the second makes
      the first unreadable, as for any two regions. A table is empty of meaningful words at entry
      (`Layout.entryD`). -/
  tabs : List (RegionName × List Nat) := []

/-- `x` is not the variable holding the key's address: the code may declare or assign `x` (the
    key's variable is bound outside and never changed). -/
def Layout.varFree (L : Layout) (x : String) : Bool :=
  match L.rom with
  | some ro => decide (x ≠ ro.var)
  | none => true

/-- Region `r` is a fixed table. -/
def Layout.isTab (L : Layout) (r : RegionName) : Bool := L.tabs.any fun t => decide (t.1 = r)

/-- Region `r` holds words fixed at generation: it is the read-only region or a fixed table. No
    write may be annotated with it, except the key load (the read-only region) and an `mstore` of
    the table's own word (a table). -/
def Layout.isRom (L : Layout) (r : RegionName) : Bool :=
  (match L.rom with
  | some ro => decide (r = ro.name)
  | none => false) || L.isTab r

/-- The names of ordinary regions, that is, of regions that are never fixed tables: those of
    `Midfall.Ir.MainMap.table` but `vk` and the tables, and the builders' defaults.
    `Layout.RomNamed` says so, and `RomNamed.isRom` reads it. -/
def Layout.plainNames : List RegionName :=
  [.data, .sel, .numer, .spow, .stack, .inv, .msm, .tr, .acc, .pcs, .bat, .pair, .out, .fr, .fmp,
   .adv, .evals, .ch, .fEval]

/-- **The read-only region, if there is one, is called `r` and its address variable `x`, and no
    fixed table has an ordinary name.** True of every layout without a read-only region and
    without tables. The acceptance triples of blocks that do not touch the key take it as their
    one hypothesis about it: a name they assign is then free (`RomNamed.varFree`) and an ordinary
    region they write is writable (`RomNamed.isRom`) as soon as it is spelled differently. -/
def Layout.RomNamed (L : Layout) (r : RegionName) (x : String) : Prop :=
  (∀ ro, L.rom = some ro → ro.name = r ∧ ro.var = x) ∧ ∀ t ∈ L.tabs, t.1 ∉ Layout.plainNames

/-- A name other than the key's address variable may be declared and assigned. -/
theorem Layout.RomNamed.varFree {L : Layout} {r : RegionName} {x : String} (h : L.RomNamed r x)
    {y : String} (hy : y ≠ x) : L.varFree y = true := by
  unfold Layout.varFree
  split
  · rename_i ro hr; simpa [(h.1 ro hr).2] using hy
  · rfl

/-- An ordinary region other than the read-only one may be written. -/
theorem Layout.RomNamed.isRom {L : Layout} {r : RegionName} {x : String} (h : L.RomNamed r x)
    {q : RegionName} (hq : q ≠ r) (hp : q ∈ Layout.plainNames := by decide) :
    L.isRom q = false := by
  have ht : L.isTab q = false := by
    rw [Layout.isTab, List.any_eq_false]
    intro t htm he
    exact h.2 t htm (of_decide_eq_true he ▸ hp)
  unfold Layout.isRom
  rw [ht, Bool.or_false]
  split
  · rename_i ro hr; simpa [(h.1 ro hr).1] using hq
  · rfl

/-- **A layout from a table of regions**, computed once by the caller; a name not in the table is
    the empty region at 0. Looking a region up walks the table and nothing else: in particular it
    never looks at the payload. -/
def Layout.ofRegions (rs : List (RegionName × Region)) (rom : Option Rom)
    (h : rs.all (fun p => decide (p.2.base + 32 * p.2.words < 2 ^ 32)) = true)
    (tabs : List (RegionName × List Nat) := []) : Layout where
  region r := (rs.lookup r).getD ⟨0, 0⟩
  bounded r := by
    -- Strategy: induction on the table; the entry found is one the hypothesis speaks of.
    induction rs with
    | nil => simp
    | cons p rs ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
        by_cases hp : r == p.1
        · simp only [List.lookup, hp, Option.getD_some]; exact h.1
        · simp only [List.lookup, hp]; exact ih h.2
  rom := rom
  tabs := tabs

/-- Byte address of word `i` of region `r`. Defined for every `i`; `i` is valid when it is below the
    region's `words`. -/
def Layout.addr (L : Layout) (r : RegionName) (i : Nat) : Nat := (L.region r).base + 32 * i

/-- **The layout's footprint**: byte `a` lies inside some region, that is, among the
    `32 * words` bytes from the region's base. Every byte that checked code writes is in the
    footprint (`Midfall.Proofs.Lowering.MemKeep`). Regions of unused names (`⟨0, 0⟩` in the
    examples) have no bytes, so they add nothing. -/
def Layout.InFootprint (L : Layout) (a : Nat) : Prop :=
  ∃ r, (L.region r).base ≤ a ∧ a < (L.region r).base + 32 * (L.region r).words

/-- The abstract state: one 256-bit word per slot. Only the slots of the current `DSet` are
    meaningful (see `DInv`). -/
abbrev Store := Slot → U256

/-- The store `σ` with slot `x` set to `v`. -/
def Store.set (σ : Store) (x : Slot) (v : U256) : Store := fun y => if y = x then v else σ y

/-- The store read off memory: every slot holds the word at its address; the variable cells (the
    failure ghost) are 0. -/
def Store.ofMem (L : Layout) (mem : Nat → UInt8) : Store := fun
  | .mem r i => loadWord mem (L.addr r i)
  | .var _ => 0

/-- The byte intervals `a` and `b` (each `(start, length)`) do not overlap. -/
def ivDisjoint (a b : Nat × Nat) : Bool := decide (a.1 + a.2 ≤ b.1) || decide (b.1 + b.2 ≤ a.1)

/-- Every valid word of a region lies below `2^32`. -/
theorem Layout.addr_lt (L : Layout) {r : RegionName} {i : Nat} (h : i < (L.region r).words) :
    L.addr r i + 32 ≤ 2 ^ 32 := by
  have := L.bounded r
  simp only [Layout.addr]
  omega

/-- `Layout.addr` of a later word of the same region. -/
theorem Layout.addr_add (L : Layout) (r : RegionName) (i k : Nat) :
    L.addr r (i + k) = L.addr r i + 32 * k := by
  simp only [Layout.addr]; omega

/-! ### Variable lists -/

/-- Variable environments: name and value, innermost binding first (the vendored `VEnv` of the EVM
    dialects). -/
abbrev Vars := List (String × U256)

/-- Innermost binding of `x` in `V` (as the vendored `VEnv.get`). -/
def look (V : List (String × U256)) (x : String) : Option U256 :=
  (V.find? (fun p => p.1 = x)).map (·.2)

/-- Update the innermost binding of `x` (as the vendored `VEnv.set`). -/
def vset : List (String × U256) → String → U256 → List (String × U256)
  | [], _, _ => []
  | (y, w) :: rest, x, v => if y = x then (x, v) :: rest else (y, w) :: vset rest x v

/-- Lookup through a new innermost binding. -/
theorem look_cons (x y : String) (v : U256) (V : List (String × U256)) :
    look ((x, v) :: V) y = if x = y then some v else look V y := by
  by_cases h : x = y <;> simp [look, List.find?, h]

/-- After `vset`, a bound variable has the new value. -/
theorem look_vset_same (V : List (String × U256)) (x : String) (v : U256)
    (hx : x ∈ V.map Prod.fst) : look (vset V x v) x = some v := by
  induction V with
  | nil => simp at hx
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      by_cases h : y = x
      · subst h; simp [vset, look_cons]
      · simp only [List.map_cons, List.mem_cons] at hx
        simp only [vset, h, ite_false, look_cons]
        exact ih (hx.resolve_left (Ne.symm h))

/-- `vset` of `x` does not change other variables. -/
theorem look_vset_ne (V : List (String × U256)) (x y : String) (v : U256) (h : x ≠ y) :
    look (vset V x v) y = look V y := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz; simp [vset, look_cons, h]
      · simp only [vset, hz, ite_false, look_cons, ih]

/-- `vset` keeps the list of names. -/
theorem vset_names (V : List (String × U256)) (x : String) (v : U256) :
    (vset V x v).map Prod.fst = V.map Prod.fst := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz; simp [vset]
      · simp [vset, hz, ih]

/-- A name in the list is bound. -/
theorem look_some_of_mem (V : List (String × U256)) (x : String) (hx : x ∈ V.map Prod.fst) :
    ∃ v, look V x = some v := by
  induction V with
  | nil => simp at hx
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      rw [look_cons]
      by_cases hz : z = x
      · exact ⟨w, by simp [hz]⟩
      · simp only [hz, ite_false]
        simp only [List.map_cons, List.mem_cons] at hx
        exact ih (hx.resolve_left (Ne.symm hz))

/-! ### Expressions -/

/-- Word expressions of straight-line code. -/
inductive WExpr

/-- Known values `K` are true of the environment `V`. -/
def KOk (K V : List (String × U256)) : Prop := ∀ x v, look K x = some v → look V x = some v

/-- Known values after `x` gets a value statically known as `o` (or unknown). -/
def kset (K : List (String × U256)) (x : String) (o : Option U256) : List (String × U256) :=
  (match o with | some v => [(x, v)] | none => []) ++ K.filter (fun p => decide (p.1 ≠ x))

/-- Lookup in a filtered list of known values. -/
theorem look_filter_ne (K : List (String × U256)) (x y : String) :
    look (K.filter (fun p => decide (p.1 ≠ x))) y = if x = y then none else look K y := by
  induction K with
  | nil => simp [look]
  | cons p K ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, ih, look_cons]
        by_cases h : z = y <;> simp [h]
      · simp only [List.filter_cons, ne_eq, hz, not_false_eq_true, decide_true, ite_true,
          look_cons, ih]
        by_cases h : z = y
        · subst h; simp [Ne.symm hz]
        · by_cases h' : x = y <;> simp [h, h']

/-- Lookup in `kset`. -/
theorem look_kset (K : List (String × U256)) (x y : String) (o : Option U256) :
    look (kset K x o) y = if x = y then o else look K y := by
  cases o with
  | none => simpa [kset] using look_filter_ne K x y
  | some v =>
      simp only [kset, List.singleton_append, look_cons, look_filter_ne]
      by_cases h : x = y <;> simp [h]

/-- Known values stay true after `x` is set to `v`, when what `kset` records about `x` is `v`. -/
theorem kset_ok {K V V' : List (String × U256)} {x : String} {o : Option U256} {v : U256}
    (hK : KOk K V) (ho : ∀ w, o = some w → w = v) (hx : look V' x = some v)
    (hy : ∀ y, x ≠ y → look V' y = look V y) : KOk (kset K x o) V' := by
  intro y w h
  rw [look_kset] at h
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true] at h; rw [ho w h]; exact hx
  · simp only [hxy, ite_false] at h; rw [hy y hxy]; exact hK y w h

/-- A known value is an entry of the list. -/
theorem look_mem {K : List (String × U256)} {x : String} {v : U256} (h : look K x = some v) :
    (x, v) ∈ K := by
  induction K with
  | nil => simp [look] at h
  | cons p K ih =>
      obtain ⟨y, w⟩ := p
      rw [look_cons] at h
      by_cases hy : y = x
      · subst hy; simp only [ite_true, Option.some.injEq] at h; subst h; simp
      · simp only [hy, ite_false] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Lookup past a prefix that does not bind `x`. -/
theorem look_append_of_not_mem {A B : List (String × U256)} {x : String}
    (h : x ∉ A.map Prod.fst) : look (A ++ B) x = look B x := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      obtain ⟨y, w⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.cons_append, look_cons, ite_eq_right (Ne.symm h.1), ih h.2]

/-! ### Words as bytes -/

namespace Bytes

/-- The 32 big-endian bytes of a word: byte 0 is the most significant. -/
def wordBytes (w : U256) : List UInt8 := (List.range 32).map fun k => byteAt w (31 - k)

/-- The bytes of the `n` words `f 0, …, f (n-1)`, in order: what memory holds where a region holds
    these words. -/
def wordsBytes (f : Nat → U256) (n : Nat) : List UInt8 := (List.range n).flatMap fun j => wordBytes
    (f j)

/-- `old` with its first `min new.length old.length` bytes replaced by those of `new`. It has the
    length of `old`. This is what `copyReturn` leaves in an output region of `old.length` bytes. -/
def overlay (new old : List UInt8) : List UInt8 :=
  (List.range old.length).map fun j => if j < new.length then new.getD j 0 else old.getD j 0


end Bytes

/-! ### The meaningful slots -/

/-- **An entry of a meaningful-slot set**: the bytes `[lo, hi)` were written. `own = some r`: they
    hold slots of region `r` with their store values. `own = none`: they hold nothing the store
    knows. An entry with `hi ≤ lo` has no byte. -/
structure DEntry where
  /-- The first byte. -/
  lo  : Nat
  /-- One past the last byte. -/
  hi  : Nat
  /-- The region whose slots the bytes hold, if any. -/
  own : Option RegionName
  deriving DecidableEq, Repr

/-- **The meaningful slots** (SPEC §5.5): the written byte intervals, each with an owner. A slot is
    meaningful when every entry that overlaps its 32 bytes is owned by its region; a byte in no
    entry was never written and is meaningful for every region. The operations keep the list
    sorted by `lo` and disjoint, with touching neighbours of one owner merged, so that it stays
    short (about one entry per maximal run written); no theorem depends on that shape. -/
structure DSet where
  /-- The written intervals. -/
  entries : List DEntry
  deriving DecidableEq, Repr

/-- Every slot (nothing written). -/
def DSet.all : DSet := ⟨[]⟩

/-- Entry `e` and the bytes `[a, b)` have a byte in common. -/
def DEntry.meets (e : DEntry) (a b : Nat) : Bool := decide (max e.lo a < min e.hi b)

/-- Slot `r[i]` is meaningful: every entry that overlaps its 32 bytes is owned by `r`. (The address
    is bound once, outside the walk over the entries.) -/
def DSet.has (L : Layout) (D : DSet) (r : RegionName) (i : Nat) : Bool :=
  let a := L.addr r i
  D.entries.all fun e => !e.meets a (a + 32) || decide (e.own = some r)

/-- The parts of `e` outside the bytes `[lo, hi)`, with `e`'s owner: `e` itself when they miss it,
    otherwise the part before and the part after, those that have a byte. -/
def DEntry.cut (lo hi : Nat) (e : DEntry) : List DEntry :=
  if e.hi ≤ lo ∨ hi ≤ e.lo then [e]
  else (if e.lo < lo then [⟨e.lo, lo, e.own⟩] else []) ++
    (if hi < e.hi then [⟨hi, e.hi, e.own⟩] else [])

/-- `e` in front of `l`: dropped when it has no byte, merged with the head of `l` when the two have
    one owner and touch or overlap. -/
def DSet.push (e : DEntry) : List DEntry → List DEntry
  | [] => if e.lo < e.hi then [e] else []
  | d :: ds =>
      if e.hi ≤ e.lo then d :: ds
      else if d.lo ≤ e.hi ∧ e.lo ≤ d.hi ∧ d.own = e.own then
        ⟨min d.lo e.lo, max d.hi e.hi, e.own⟩ :: ds
      else e :: d :: ds

/-- Of two overlapping entries `d` and `e`: the bytes before their common part, with the owner of
    the entry that starts first. -/
def DEntry.before (d e : DEntry) : DEntry :=
  if d.lo ≤ e.lo then ⟨d.lo, e.lo, d.own⟩ else ⟨e.lo, d.lo, e.own⟩

/-- Of two overlapping entries `d` and `e`: their common bytes, with no owner. -/
def DEntry.common (d e : DEntry) : DEntry := ⟨max d.lo e.lo, min d.hi e.hi, none⟩

/-- Of two overlapping entries `d` and `e`: the bytes after their common part, with the owner of
    the entry that ends last. -/
def DEntry.after (d e : DEntry) : DEntry :=
  if e.hi ≤ d.hi then ⟨e.hi, d.hi, d.own⟩ else ⟨d.hi, e.hi, e.own⟩

/-- **Insert `e` into `l`.** Walking a sorted list: an entry of `e`'s owner that touches or
    overlaps `e` is merged into it; an entry wholly before `e` is kept; where an entry of another
    owner overlaps `e`, the two are replaced by the part before, the common part with no owner, and
    the part after, which is inserted further. Correct for any list (`bad_ins`). -/
def DSet.ins (e : DEntry) : List DEntry → List DEntry
  | [] => DSet.push e []
  | d :: ds =>
      if e.hi ≤ e.lo then d :: ds
      else if d.lo ≤ e.hi ∧ e.lo ≤ d.hi ∧ d.own = e.own then
        DSet.ins ⟨min d.lo e.lo, max d.hi e.hi, e.own⟩ ds
      else if e.hi ≤ d.lo then e :: d :: ds
      else if d.hi ≤ e.lo then DSet.push d (DSet.ins e ds)
      else DSet.push (d.before e) (DSet.push (d.common e) (DSet.ins (d.after e) ds))

/-- **After a write** that gives the `w` slots `r[i] … r[i+w-1]` their store values: cut their
    bytes out of every entry, then insert them with owner `r`. -/
def DSet.write (L : Layout) (D : DSet) (r : RegionName) (i w : Nat) : DSet :=
  ⟨DSet.ins ⟨L.addr r i, L.addr r i + 32 * w, some r⟩
    (D.entries.flatMap (DEntry.cut (L.addr r i) (L.addr r i + 32 * w)))⟩

/-- One step of `joinL`: put `d` into the list `l`, where `k` puts the rest of the first list
    (`k = joinL ds`). Walking a sorted `l`: an entry equal to `d` is shared and kept once; an entry
    wholly before `d` is kept; when `d` is wholly before the head, `d` goes first; when they
    overlap otherwise, `d` is inserted (`ins`) into the join of the rest. -/
def DSet.joinStep (d : DEntry) (k : List DEntry → List DEntry) : List DEntry → List DEntry
  | [] => DSet.push d (k [])
  | e :: es =>
      if d = e then DSet.push d (k es)
      else if d.hi ≤ e.lo then DSet.push d (k (e :: es))
      else if e.hi ≤ d.lo then DSet.push e (DSet.joinStep d k es)
      else DSet.ins d (k (e :: es))

/-- The join of two entry lists: a merge of two sorted lists, linear in their lengths when they
    differ in few places (the two paths of a conditional share most entries). Its bad bytes are
    those of both lists, for any lists (`bad_joinL`). -/
def DSet.joinL : List DEntry → List DEntry → List DEntry
  | [], l => l
  | d :: ds, l => DSet.joinStep d (DSet.joinL ds) l

/-- **Meaningful on both paths** (the join of two paths): every entry of `D₁` put into `D₂`. -/
def DSet.join (D₁ D₂ : DSet) : DSet := ⟨DSet.joinL D₁.entries D₂.entries⟩

/-- **No slot touching `[lo, hi)` is meaningful**: cut the bytes out of every entry, then insert
    them with no owner. The generator's entry state is `DSet.all.kill 0x80 base` (SPEC §12.1). -/
def DSet.kill (D : DSet) (lo hi : Nat) : DSet :=
  ⟨DSet.ins ⟨lo, hi, none⟩ (D.entries.flatMap (DEntry.cut lo hi))⟩

/-! #### Bad bytes: the one notion every proof goes through -/

/-- Byte `x` is *bad for* region `r` in entry `e`: `e` contains it and is not owned by `r`. -/
def DEntry.Bad (e : DEntry) (r : RegionName) (x : Nat) : Prop :=
  e.lo ≤ x ∧ x < e.hi ∧ e.own ≠ some r

/-- Byte `x` is *bad for* region `r` in the list `l`: some entry of `l` contains it and is not
    owned by `r`. -/
def DSet.Bad (l : List DEntry) (r : RegionName) (x : Nat) : Prop := ∃ e ∈ l, e.Bad r x

/-- No byte is bad in the empty list. Used by the operation lemmas below. -/
theorem DSet.bad_nil (r : RegionName) (x : Nat) : ¬ DSet.Bad [] r x := by simp [DSet.Bad]

/-- A byte is bad in `e :: l` when it is bad in `e` or in `l`. Used by the lemmas below. -/
theorem DSet.bad_cons (e : DEntry) (l : List DEntry) (r : RegionName) (x : Nat) :
    DSet.Bad (e :: l) r x ↔ e.Bad r x ∨ DSet.Bad l r x := by simp [DSet.Bad]

/-- **`has` reads the bad bytes**: slot `r[i]` is meaningful exactly when none of its 32 bytes is
    bad for `r`. Every closed form below goes through it. -/
theorem DSet.has_iff (L : Layout) (D : DSet) (r : RegionName) (i : Nat) :
    D.has L r i = true ↔
      ∀ x, L.addr r i ≤ x → x < L.addr r i + 32 → ¬ DSet.Bad D.entries r x := by
  -- Strategy: entry by entry, "misses the slot or owned by `r`" is "no byte of the slot is in the
  -- entry unless owned by `r`". (1) A bad byte of the slot lies in an entry that meets the slot,
  -- so that entry is owned by `r`, a contradiction. (2) Conversely, an entry not owned by `r`
  -- that met the slot would make the byte `max e.lo (L.addr r i)` bad.
  simp only [DSet.has, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    DEntry.meets, decide_eq_false_iff_not, decide_eq_true_eq, DSet.Bad, DEntry.Bad, not_exists,
    not_and]
  constructor
  · -- (1)
    intro h x h1 h2 e he h3 h4 h5
    rcases h e he with h6 | h6
    · omega
    · exact h5 h6
  · -- (2)
    intro h e he
    by_cases ho : e.own = some r
    · exact Or.inr ho
    · exact Or.inl fun hm =>
        h (max e.lo (L.addr r i)) (by omega) (by omega) e he (by omega) (by omega) ho

/-- **Cutting** `[lo, hi)` removes exactly those bytes from the bad ones. Used by the closed forms
    of `write` and `kill`. -/
theorem DSet.bad_cut (lo hi : Nat) (l : List DEntry) (r : RegionName) (x : Nat) :
    DSet.Bad (l.flatMap (DEntry.cut lo hi)) r x ↔ DSet.Bad l r x ∧ ¬ (lo ≤ x ∧ x < hi) := by
  -- Strategy: (1) for one entry, by cases on the branches of `DEntry.cut` and on the owner, the
  -- pieces' bytes are the entry's bytes outside `[lo, hi)` (`omega`); (2) the list is the union of
  -- the pieces of its entries.
  -- (1)
  have key : ∀ e : DEntry,
      (∃ p ∈ e.cut lo hi, p.Bad r x) ↔ e.Bad r x ∧ ¬ (lo ≤ x ∧ x < hi) := by
    intro e
    unfold DEntry.cut
    by_cases h1 : e.hi ≤ lo ∨ hi ≤ e.lo
    · rw [ite_eq_left h1]
      by_cases ho : e.own = some r <;> simp [DEntry.Bad, ho] <;> omega
    · rw [ite_eq_right h1]
      by_cases h2 : e.lo < lo <;> by_cases h3 : hi < e.hi <;> by_cases ho : e.own = some r <;>
        simp [DEntry.Bad, h2, h3, ho] <;> omega
  -- (2)
  simp only [DSet.Bad, List.mem_flatMap]
  constructor
  · rintro ⟨p, ⟨e, he, hp⟩, hb⟩
    have := (key e).1 ⟨p, hp, hb⟩
    exact ⟨⟨e, he, this.1⟩, this.2⟩
  · rintro ⟨⟨e, he, hb⟩, hn⟩
    obtain ⟨p, hp, hb'⟩ := (key e).2 ⟨hb, hn⟩
    exact ⟨p, ⟨e, he, hp⟩, hb'⟩

/-- **Merging** two entries of one owner that touch or overlap into the entry from the first start
    to the last end changes no byte's status. Used by `bad_push` and `bad_ins`. -/
theorem DEntry.bad_merge {d e : DEntry} (r : RegionName) (x : Nat)
    (h1 : d.lo ≤ e.hi) (h2 : e.lo ≤ d.hi) (ho : d.own = e.own) :
    DEntry.Bad ⟨min d.lo e.lo, max d.hi e.hi, e.own⟩ r x ↔ d.Bad r x ∨ e.Bad r x := by
  simp only [DEntry.Bad, ho]
  by_cases h : e.own = some r <;> simp [h] <;> omega

/-- **Splitting** two overlapping entries of different owners into the part before, the common part
    with no owner, and the part after changes no byte's status: on the common part some owner is
    not `r`. Used by `bad_ins`. -/
theorem DEntry.bad_split {d e : DEntry} (r : RegionName) (x : Nat) (h1 : d.lo < e.hi)
    (h2 : e.lo < d.hi) (ho : d.own ≠ e.own) :
    (d.before e).Bad r x ∨ (d.common e).Bad r x ∨ (d.after e).Bad r x ↔
      d.Bad r x ∨ e.Bad r x := by
  unfold DEntry.before DEntry.common DEntry.after DEntry.Bad
  by_cases hd : d.own = some r
  · have he : e.own ≠ some r := fun h => ho (hd.trans h.symm)
    by_cases h3 : d.lo ≤ e.lo <;> by_cases h4 : e.hi ≤ d.hi <;> simp [h3, h4, hd, he] <;> omega
  · by_cases he : e.own = some r <;> by_cases h3 : d.lo ≤ e.lo <;> by_cases h4 : e.hi ≤ d.hi <;>
      simp [h3, h4, hd, he] <;> omega

/-- **Pushing** `e` in front of a list adds `e`'s bad bytes. Used by `bad_ins`. -/
theorem DSet.bad_push (e : DEntry) (l : List DEntry) (r : RegionName) (x : Nat) :
    DSet.Bad (DSet.push e l) r x ↔ e.Bad r x ∨ DSet.Bad l r x := by
  -- Strategy: one case per branch of `push`: (1) an empty `e` has no byte, (2) a merge with the
  -- head is `bad_merge`, (3) otherwise `e` is consed.
  cases l with
  | nil =>
      simp only [DSet.push]
      split <;> simp [DSet.bad_cons, DSet.bad_nil, DEntry.Bad] <;> omega
  | cons d ds =>
      simp only [DSet.push]
      split
      · -- (1)
        have : ¬ e.Bad r x := by simp only [DEntry.Bad]; omega
        simp [this]
      split
      · -- (2)
        rename_i h0 h
        rw [DSet.bad_cons, DSet.bad_cons, DEntry.bad_merge r x h.1 h.2.1 h.2.2]
        simp only [or_assoc, or_comm]
      · -- (3)
        rw [DSet.bad_cons]

/-- **Inserting** `e` into any list adds `e`'s bad bytes: a byte is bad afterwards exactly when it
    is bad in `e` or in the list. Used by the closed forms of `write`, `join` and `kill`. -/
theorem DSet.bad_ins (e : DEntry) (l : List DEntry) (r : RegionName) (x : Nat) :
    DSet.Bad (DSet.ins e l) r x ↔ e.Bad r x ∨ DSet.Bad l r x := by
  -- Strategy: induction on `l`, for every `e` (a merge or a split inserts another entry into the
  -- tail). One case per branch of `ins`: (1) an empty `e` has no byte; (2) a merge is
  -- `bad_merge`; (3) `e` before the head is consed; (4) a head before `e` is `bad_push`; (5) a
  -- split is `bad_split` and `bad_push`.
  induction l generalizing e with
  | nil => exact DSet.bad_push e [] r x
  | cons d ds ih =>
      simp only [DSet.ins]
      split
      · -- (1)
        have : ¬ e.Bad r x := by simp only [DEntry.Bad]; omega
        simp [this]
      split
      · -- (2)
        rename_i h0 h
        rw [ih, DEntry.bad_merge r x h.1 h.2.1 h.2.2, DSet.bad_cons]
        simp only [or_assoc, or_left_comm]
      split
      · -- (3)
        rw [DSet.bad_cons, DSet.bad_cons]
      split
      · -- (4)
        rw [DSet.bad_push, ih, DSet.bad_cons]
        simp only [or_left_comm]
      · -- (5)
        rename_i h0 hm h1 h2
        have ho : d.own ≠ e.own := fun h => hm ⟨by omega, by omega, h⟩
        have hs := DEntry.bad_split r x (by omega) (by omega) ho
        rw [DSet.bad_push, DSet.bad_push, ih, DSet.bad_cons]
        simp only [← or_assoc] at hs ⊢
        rw [hs, @or_comm (d.Bad r x)]

/-- A step of the join adds the bad bytes of `d` and of the rest of the first list, given that `k`
    adds those of the rest. Used by `bad_joinL`. -/
theorem DSet.bad_joinStep (d : DEntry) (ds : List DEntry) (k : List DEntry → List DEntry)
    (r : RegionName) (x : Nat)
    (hk : ∀ l, DSet.Bad (k l) r x ↔ DSet.Bad ds r x ∨ DSet.Bad l r x) (l : List DEntry) :
    DSet.Bad (DSet.joinStep d k l) r x ↔ DSet.Bad (d :: ds) r x ∨ DSet.Bad l r x := by
  -- Strategy: induction on `l`, one case per branch of `joinStep`, each `bad_push` or `bad_ins`
  -- with `hk`: (1) a shared entry (`d = e`) counts once; (2) `d` first; (3) the head first, by
  -- the induction hypothesis; (4) an overlap, `d` inserted.
  induction l with
  | nil => simp only [DSet.joinStep, DSet.bad_push, hk, DSet.bad_cons]; simp [DSet.bad_nil]
  | cons e es ih =>
      simp only [DSet.joinStep]
      split
      · -- (1)
        rename_i h
        subst h
        rw [DSet.bad_push, hk, DSet.bad_cons, DSet.bad_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      split
      · -- (2)
        rw [DSet.bad_push, hk, DSet.bad_cons, DSet.bad_cons d ds, or_assoc]
      split
      · -- (3)
        rw [DSet.bad_push, ih, DSet.bad_cons, DSet.bad_cons]
        simp only [or_left_comm]
      · -- (4)
        rw [DSet.bad_ins, hk, DSet.bad_cons, DSet.bad_cons d ds, or_assoc]

/-- **Joining** two lists adds their bad bytes: a byte is bad in the join exactly when it is bad
    in one of them, for any lists. Used by `has_join`. -/
theorem DSet.bad_joinL (a b : List DEntry) (r : RegionName) (x : Nat) :
    DSet.Bad (DSet.joinL a b) r x ↔ DSet.Bad a r x ∨ DSet.Bad b r x := by
  induction a generalizing b with
  | nil => simp [DSet.joinL, DSet.bad_nil]
  | cons d ds ih => exact DSet.bad_joinStep d ds _ r x (fun l => ih l) b

/-! #### The closed forms -/

/-- Every slot is in `DSet.all`. -/
theorem DSet.has_all (L : Layout) (r : RegionName) (i : Nat) : DSet.all.has L r i = true := rfl

/-- **Membership after a write** of the run `r₀[i₀] … r₀[i₀+w-1]`: a slot of the run, or a slot
    meaningful before whose bytes miss the run's bytes. An empty run (`w = 0`) has no byte, so it
    changes nothing; `ivDisjoint` alone would wrongly count a slot containing the address as hit.
    Every proof about a write goes through this equation. -/
theorem DSet.has_write (L : Layout) (D : DSet) (r₀ : RegionName) (i₀ w : Nat)
    (r : RegionName) (i : Nat) :
    (D.write L r₀ i₀ w).has L r i =
      ((r == r₀ && decide (i₀ ≤ i ∧ i < i₀ + w)) ||
        (D.has L r i &&
          (decide (w = 0) || ivDisjoint (L.addr r i, 32) (L.addr r₀ i₀, 32 * w)))) := by
  -- Strategy: (1) after the write, a byte is bad for `r` when it is in the run and `r ≠ r₀`, or
  -- bad before and outside the run (`bad_ins`, `bad_cut`); (2) a slot that meets the run's bytes
  -- is meaningful only if it is of `r₀`, and then it lies in the run (same base); (3) otherwise
  -- its bytes miss the run and it is meaningful as before; (4) conversely, a slot of the run has
  -- no bad byte (all its bytes are in the run, owned by `r₀`), nor has a slot meaningful before
  -- whose bytes miss the run.
  -- (1)
  have hb : ∀ x, DSet.Bad (D.write L r₀ i₀ w).entries r x ↔
      ((L.addr r₀ i₀ ≤ x ∧ x < L.addr r₀ i₀ + 32 * w) ∧ r ≠ r₀) ∨
        (DSet.Bad D.entries r x ∧ ¬ (L.addr r₀ i₀ ≤ x ∧ x < L.addr r₀ i₀ + 32 * w)) := by
    intro x
    simp only [DSet.write, DSet.bad_ins, DSet.bad_cut, DEntry.Bad, ne_eq, Option.some.injEq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | h)
      · exact Or.inl ⟨⟨h1, h2⟩, fun h => h3 h.symm⟩
      · exact Or.inr h
    · rintro (⟨⟨h1, h2⟩, h3⟩ | h)
      · exact Or.inl ⟨h1, h2, fun h => h3 h.symm⟩
      · exact Or.inr h
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ivDisjoint,
    DSet.has_iff, hb]
  constructor
  · intro h
    by_cases hd : w = 0 ∨ L.addr r i + 32 ≤ L.addr r₀ i₀ ∨ L.addr r₀ i₀ + 32 * w ≤ L.addr r i
    · -- (3)
      refine Or.inr ⟨fun x h1 h2 hx => h x h1 h2 (Or.inr ⟨hx, by omega⟩), ?_⟩
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr hd
    · -- (2)
      by_cases hr : r = r₀
      · subst hr
        simp only [Layout.addr] at hd
        exact Or.inl ⟨rfl, by omega, by omega⟩
      · exact absurd (Or.inl ⟨⟨by omega, by omega⟩, hr⟩)
          (h (max (L.addr r i) (L.addr r₀ i₀)) (by omega) (by omega))
  · -- (4)
    rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2⟩) x hx1 hx2 hx
    · rcases hx with ⟨_, h⟩ | ⟨_, h⟩
      · exact h rfl
      · simp only [Layout.addr] at hx1 hx2 h; omega
    · rcases hx with ⟨⟨h3, h4⟩, _⟩ | ⟨h3, _⟩
      · omega
      · exact h1 x hx1 hx2 h3

/-- **Membership after a write, as a proposition** about slot indices and region bases: a slot is
    meaningful after writing `w` words at `r₀[i₀]` iff it is one of them, or it was meaningful and
    its 32 bytes miss the written bytes. With `Layout.addr` unfolded in the goal, `grind` closes
    slot-set obligations from it (SPEC §5.8, "Making a triple cheaper"). A restatement of
    `has_write`. -/
theorem DSet.has_write_iff (L : Layout) (D : DSet) (r₀ : RegionName) (i₀ w : Nat)
    (r : RegionName) (i : Nat) :
    (D.write L r₀ i₀ w).has L r i = true ↔
      (r = r₀ ∧ i₀ ≤ i ∧ i < i₀ + w) ∨
        (D.has L r i = true ∧ (w = 0 ∨
          (L.region r).base + 32 * i + 32 ≤ (L.region r₀).base + 32 * i₀ ∨
          (L.region r₀).base + 32 * i₀ + 32 * w ≤ (L.region r).base + 32 * i)) := by
  rw [DSet.has_write]
  simp only [ivDisjoint, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [Layout.addr]

/-- **Membership after a join** is membership in both: a byte is bad in the join exactly when it is
    bad on one side (`bad_joinL`). -/
theorem DSet.has_join (L : Layout) (D₁ D₂ : DSet) (r : RegionName) (i : Nat) :
    (D₁.join D₂).has L r i = (D₁.has L r i && D₂.has L r i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, DSet.has_iff, DSet.join, DSet.bad_joinL]
  constructor
  · intro h
    exact ⟨fun x h1 h2 hb => h x h1 h2 (Or.inl hb), fun x h1 h2 hb => h x h1 h2 (Or.inr hb)⟩
  · rintro ⟨h1, h2⟩ x hx1 hx2 (hb | hb)
    · exact h1 x hx1 hx2 hb
    · exact h2 x hx1 hx2 hb

/-- **Membership after a join, as a proposition**: meaningful in both sets. A restatement of
    `has_join` for `simp` and `grind`. -/
theorem DSet.has_join_iff (L : Layout) (D₁ D₂ : DSet) (r : RegionName) (i : Nat) :
    (D₁.join D₂).has L r i = true ↔ D₁.has L r i = true ∧ D₂.has L r i = true := by
  rw [DSet.has_join, Bool.and_eq_true]

/-- A slot in the join is in the left set (a corollary of `has_join`). -/
theorem DSet.has_join_left {L : Layout} {D₁ D₂ : DSet} {r : RegionName} {i : Nat}
    (h : (D₁.join D₂).has L r i = true) : D₁.has L r i = true := by
  rw [DSet.has_join, Bool.and_eq_true] at h
  exact h.1

/-- A slot in the join is in the right set (a corollary of `has_join`). -/
theorem DSet.has_join_right {L : Layout} {D₁ D₂ : DSet} {r : RegionName} {i : Nat}
    (h : (D₁.join D₂).has L r i = true) : D₂.has L r i = true := by
  rw [DSet.has_join, Bool.and_eq_true] at h
  exact h.2

/-- **Membership after a kill** of `[lo, hi)`: meaningful before, and the slot's bytes miss the
    interval. An empty interval (`hi ≤ lo`) changes nothing; `ivDisjoint` alone would wrongly count
    a slot containing `lo` as hit. -/
theorem DSet.has_kill (L : Layout) (D : DSet) (lo hi : Nat) (r : RegionName) (i : Nat) :
    (D.kill lo hi).has L r i =
      (D.has L r i && (decide (hi ≤ lo) || ivDisjoint (L.addr r i, 32) (lo, hi - lo))) := by
  -- Strategy: (1) after the kill a byte is bad for every region when it is in `[lo, hi)`,
  -- otherwise as before (`bad_ins`, `bad_cut`); (2) a slot meaningful after the kill was
  -- meaningful before, and its bytes miss a non-empty interval, else the byte
  -- `max (L.addr r i) lo` would be bad; (3) conversely no byte of such a slot is bad.
  -- (1)
  have hb : ∀ x, DSet.Bad (D.kill lo hi).entries r x ↔
      (lo ≤ x ∧ x < hi) ∨ (DSet.Bad D.entries r x ∧ ¬ (lo ≤ x ∧ x < hi)) := by
    intro x
    simp only [DSet.kill, DSet.bad_ins, DSet.bad_cut, DEntry.Bad, ne_eq, reduceCtorEq,
      not_false_eq_true, and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ivDisjoint, DSet.has_iff, hb]
  constructor
  · -- (2)
    intro h
    refine ⟨fun x h1 h2 hx => h x h1 h2 (Or.inr ⟨hx, ?_⟩), ?_⟩
    · intro hx'
      exact h x h1 h2 (Or.inl hx')
    · by_cases hd : hi ≤ lo ∨ L.addr r i + 32 ≤ lo ∨ lo + (hi - lo) ≤ L.addr r i
      · rcases hd with hd | hd
        · exact Or.inl hd
        · exact Or.inr hd
      · exact absurd (Or.inl ⟨by omega, by omega⟩)
          (h (max (L.addr r i) lo) (by omega) (by omega))
  · -- (3)
    rintro ⟨h1, h2⟩ x hx1 hx2 hx
    rcases hx with ⟨h3, h4⟩ | ⟨h3, _⟩
    · omega
    · exact h1 x hx1 hx2 h3

/-- **Membership after a kill, as a proposition** about slot indices and region bases: meaningful
    before, and the interval `[lo, hi)` is empty or misses the slot's 32 bytes. A restatement of
    `has_kill` for `simp` and `grind` (with `lo + (hi - lo)` simplified to `hi`, which is the same
    whenever the interval is not empty). -/
theorem DSet.has_kill_iff (L : Layout) (D : DSet) (lo hi : Nat) (r : RegionName) (i : Nat) :
    (D.kill lo hi).has L r i = true ↔
      D.has L r i = true ∧ (hi ≤ lo ∨ (L.region r).base + 32 * i + 32 ≤ lo ∨
        hi ≤ (L.region r).base + 32 * i) := by
  rw [DSet.has_kill]
  simp only [ivDisjoint, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [Layout.addr]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega

/-! #### Closing slot-set goals -/

/-- **`slots [d₁, …]` closes a slot-set goal** (SPEC §5.8, "Making a triple cheaper"): a goal
    `DLe L D D'` ("every slot meaningful in `D` is meaningful in `D'`") or an already introduced
    membership goal, where both sets are built from `DSet.write`, `DSet.kill`, `DSet.join` and
    `DSet.all`. It introduces the slot if needed, unfolds the definitions `d₁, …` and rewrites every
    membership with the propositional closed forms (`has_write_iff`, `has_kill_iff`,
    `has_join_iff`, `has_all`) and `Layout.addr` in the goal and in every hypothesis, then calls
    `grind`, which decides the resulting linear arithmetic over slot indices and region bases
    with case splits. Hypotheses that relate region bases (for example that two written ranges
    are disjoint) are used if they are in the context. `slots` alone unfolds nothing. -/
macro "slots" " [" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try intro _ _ _); simp only [$xs,*, DSet.has_write_iff, DSet.has_kill_iff,
    DSet.has_join_iff, DSet.has_all, Layout.addr] at *; grind))

/-- **`slots` closes a slot-set goal**: `slots [d₁, …]` with no definition to unfold. (Written
    out rather than as `slots []`, which would splice an empty list into `simp only [, …]`.) -/
macro "slots" : tactic =>
  `(tactic| ((try intro _ _ _); simp only [DSet.has_write_iff, DSet.has_kill_iff,
    DSet.has_join_iff, DSet.has_all, Layout.addr] at *; grind))

end Midfall.Ir
