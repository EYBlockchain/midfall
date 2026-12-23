import Midfall.Ir.Blocks.Quotient.Records
import Midfall.Ir.Blocks.Comments.Quotient

/-!
# Midfall.Ir.Blocks.Quotient.Dispatch: the interpreter's switch and loop

## Purpose
The quotient interpreter's loop: one iteration fetches the opcode, advances the cursor and
switches on the opcode over the arms of the opcodes the program uses, and the `default` that
reverts. An iteration is annotated from the abstract state (`QAbs`) and the instruction; the text
does not depend on them, so every iteration erases to the same Yul (the check compares them).
Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qOpsAll`, `qOps`: the opcodes in the order their arms are printed; those a program uses.
* `qFmt`: the comment lines before each case (`Comments.Quotient.limbCases` and
  `Comments.Quotient.opcode`, in `Midfall.Ir.Blocks.Comments.Quotient`).
* `qArmPC`: the arm of an opcode; `foldArgs`: the operands of a `fold_selector`.
* `fetchPC`: the opcode fetch.
* `iterPC`: one iteration.
* `qLoopPC`: the loop, one iteration per instruction of the program.

The loop prints (indented by 16)

```
for { } lt(q_pc, q_end) { } {
    // (four comment lines)
    let q_op := byte(0, mload(q_pc))
    q_pc := add(q_pc, 1)

    switch q_op
    // VM 0x05 PUSH_MEM_U16 (bytes): next two bytes are a short memory pointer.
    case 0x05 {
```

The cases are in the template's order (`qOpsAll`), not in the order of the opcodes. As the
template (`op_usage`), the builder prints only the arms the program uses: the deployed program's
eleven, for example. The comment about limbs stands before the first limb arm printed.

## Main statements
* `op_mem_all`, `op_mem`: every instruction's opcode has an arm; it is printed when the program has
  the instruction.
* `selSw_op`: the switch selects the instruction's arm.
* `iterPC_toACode`, `qLoopPC_toACode`: the iteration and the loop, decorations dropped (`rfl`).

## Proof strategy
`rfl`; `selSw_op`: the first case whose key is the opcode exists, and its arm is the opcode's.

## Assumptions
None. The generated bodies of the native arms are the parameter `nb`.

## References
SPEC §7.1, §9 ("Text"); PLAN §3 decisions 47 and 65; template `QuotientNumeratorBlock.yul` lines
343–351 (loop head, fetch), 753–768 and 888 (the comment before the limb arms), 1182–1186
(default); deployed contract lines 1608–2480.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- **The opcodes the interpreter can have an arm for, in the order the arms are printed.** -/
def qOpsAll : List Nat :=
  [0x05, 0x06, 0x07, 0x08, 0x09, 0x0c, 0x0d, 0x10, 0x11, 0x13, 0x14, 0x15, 0x1c, 0x21, 0x19, 0x1f,
    0x1b, 0x0b]

/-- **The arms printed for a program**: the opcodes it uses, in the printed order (the template's
    `op_usage`). -/
def qOps (prog : List QInstr) : List Nat := qOpsAll.filter fun o => prog.any (·.op == o)

/-- The opcodes whose arm stands under the comment about limbs. -/
def isLimb (o : Nat) : Bool := o == 0x1c || o == 0x21

/-- How the cases are written, for the arms `ops`: the comment lines before each, and before the
    default (index `ops.length`). -/
def qFmt (ops : List Nat) (j : Nat) : CaseFmt where
  pre := (if isLimb (ops.getD j 0) && !(ops.take j).any isLimb then Comments.Quotient.limbCases
    else []) ++ Comments.Quotient.opcode (ops.getD j 0)

/-- Every instruction's opcode has an arm. -/
theorem op_mem_all (i : QInstr) : i.op ∈ qOpsAll := by
  cases i with
  | native n => cases n <;> simp [QInstr.op, NK.op, qOpsAll]
  | _ => simp [QInstr.op, qOpsAll]

/-- **The arm of every instruction of the program is printed.** -/
theorem op_mem {prog : List QInstr} {i : QInstr} (h : i ∈ prog) : i.op ∈ qOps prog :=
  List.mem_filter.mpr ⟨op_mem_all i, List.any_eq_true.mpr ⟨i, h, by simp⟩⟩

/-- An opcode is one byte. -/
theorem op_lt (i : QInstr) : i.op < 256 := by
  have h : ∀ o ∈ qOpsAll, o < 256 := by decide
  exact h _ (op_mem_all i)

/-- **The switch selects the instruction's arm**: when the opcodes `ops` (one byte each) contain
    `o`, the first case whose key is `o` is that of `o`. -/
theorem selSw_op {ops : List Nat} (hops : ∀ x ∈ ops, x < 256) {o : Nat} (ho : o ∈ ops) :
    ops.getD (selSw ops.length (ops.getD · 0) (BitVec.ofNat 256 o)) 0 = o := by
  -- Strategy: some index has the key `o`, so the search succeeds; what it finds has that key, and
  -- words below 256 are equal only when the numbers are.
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
  have e : ∀ k (hk : k < ops.length), ops.getD k 0 = ops[k] := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hk]
  cases hf : (List.range ops.length).find? fun k =>
      decide (BitVec.ofNat 256 (ops.getD k 0) = BitVec.ofNat 256 ops[j]) with
  | none =>
      have := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      exact absurd (by rw [e j hj]; exact decide_eq_true rfl) this
  | some k =>
      have hk : k < ops.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have h := List.find?_some hf
      simp only [selSw, hf, Option.getD_some]
      simp only [e k hk, decide_eq_true_eq] at h ⊢
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (hops _ (List.getElem_mem hk))
        (by decide : 256 < 2 ^ 256)), Nat.mod_eq_of_lt (Nat.lt_trans
        (hops _ (List.getElem_mem hj)) (by decide : 256 < 2 ^ 256))] using this

/-- The printed opcodes are one byte each. -/
theorem qOps_lt (prog : List QInstr) : ∀ x ∈ qOps prog, x < 256 := by
  have h : ∀ o ∈ qOpsAll, o < 256 := by decide
  exact fun x hx => h x (List.mem_filter.mp hx).1

/-- The bucket and the power of a `fold_selector` (0 for any other instruction). -/
def foldArgs : QInstr → Nat × Nat
  | .foldSelector idx gap => (idx, gap)
  | _ => (0, 0)

section
variable (cfg : QCfg) (len : Nat) (ro : Rom) (nb : NK → List PCode) (ops : List Nat)

/-- **The arm of an opcode**, in an iteration at abstract state `a`, instruction `i`: the arm of
    `i`'s opcode is annotated from `i`, the others carry default annotations (they are never
    checked). Any number that is no opcode gives the `default`, which reverts. -/
def qArmPC (a : QAbs) (i : QInstr) : Nat → List PCode
  | 0x05 => pushMemU16PC cfg len a.depth (match i with | .pushMem p => p | _ => 0)
  | 0x06 => popPC .addmod Comments.Quotient.add a.depth
  | 0x07 => popPC .mulmod Comments.Quotient.mul a.depth
  | 0x08 => negPC
  | 0x09 => pushConstU8PC cfg a.depth (match i with | .pushConstU8 c => c | _ => 0)
  | 0x0c => constU8PC cfg .addmod Comments.Quotient.addConst
      (match i with | .addConstU8 c => c | _ => 0)
  | 0x0d => constU8PC cfg .mulmod Comments.Quotient.mulConst
      (match i with | .mulConstU8 c => c | _ => 0)
  | 0x10 => memU16PC cfg len .addmod Comments.Quotient.addMem
      (match i with | .addMemU16 p => p | _ => 0)
  | 0x11 => memU16PC cfg len .mulmod Comments.Quotient.mulMem
      (match i with | .mulMemU16 p => p | _ => 0)
  | 0x13 => addConstMemPC cfg len ro (a.off + 1)
      (match i with | .addConstMem p c => (p, c) | _ => (0, 0))
  | 0x14 => addProdPC cfg len ro (a.off + 1)
      (match i with | .addProd p q => (p, q) | _ => (0, 0))
  | 0x15 => runPC cfg len ro (a.off + 1) (match i with | .runProdConst ts => ts | _ => [])
  | 0x1c => lin7PC cfg len ro (a.off + 1) a.depth (match i with | .lin7 ts => ts | _ => [])
  | 0x21 => modarith7PC cfg len ro a.off a.depth
      (match i with | .modarith7 m => m | _ => ⟨none, none, [], [], [], [], []⟩)
  | 0x19 => nativePermPC cfg len (nb .perm)
  | 0x1f => nativeLookupPC cfg len (nb .lookup)
  | 0x1b => nativeIdentPC cfg len nb (match i with | .native (.ident k) => k | _ => 0)
  | 0x0b => foldSelectorPC cfg len (foldArgs i).1 (foldArgs i).2
  | _ => [.revert0]

/-- **The opcode fetch**: the byte at the cursor, then the cursor advanced by one. -/
def fetchPC (op : Nat) : List PCode :=
  [.pre Comments.Quotient.fetch
     (.letE "q_op" (.rom .byte0 (pv "q_pc") op)),
   advPC 1]

/-- **One iteration** at abstract state `a`, instruction `i`, with the arms of the opcodes `ops`:
    the fetch, then the switch, whose case `j` is the arm of `ops[j]`. -/
def iterPC (a : QAbs) (i : QInstr) : List PCode :=
  fetchPC i.op ++
  [.pre [.blank] (.switch (pv "q_op") ops.length (ops.getD · 0)
    (fun j => qArmPC cfg len ro nb a i (ops.getD j 0)) (qFmt ops))]

/-- An iteration, decorations dropped. -/
theorem iterPC_toACode (a : QAbs) (i : QInstr) : toACodeL (iterPC cfg len ro nb ops a i) =
    [.letE "q_op" (.rom .byte0 (av "q_pc") i.op), .assign "q_pc" (aadd (av "q_pc") (al 1)),
     .switch (av "q_op") ops.length (ops.getD · 0)
       (fun j => toACodeL (qArmPC cfg len ro nb a i (ops.getD j 0)))] := rfl

end

/-- **The interpreter loop**: `for { } lt(q_pc, q_end) { } { … }`, one iteration per instruction,
    iteration `j` annotated by the abstract state before instruction `j`; the arms are those of the
    opcodes the program uses. -/
def qLoopPC (cfg : QCfg) (prog : List QInstr) (nb : NK → List PCode) : PCode :=
  let len := (encodeProg prog).length
  let ro := qRom cfg prog
  let ops := qOps prog
  .forN prog.length [] (.op2 .lt (pv "q_pc") (pv "q_end")) (fun _ => [])
    (fun j => iterPC cfg len ro nb ops (absAt prog j) (prog.getD j .neg)) .lineSp

/-- **The loop, decorations dropped.** -/
theorem qLoopPC_toACode (cfg : QCfg) (prog : List QInstr) (nb : NK → List PCode) :
    (qLoopPC cfg prog nb).toACode =
      .forN prog.length [] (.op2 .lt (av "q_pc") (av "q_end")) (fun _ => [])
        (fun j => toACodeL (iterPC cfg (encodeProg prog).length (qRom cfg prog) nb (qOps prog)
          (absAt prog j) (prog.getD j .neg))) := rfl

end Midfall.Ir.Qvm
