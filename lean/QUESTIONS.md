# Questions

## Why is `MachineState.pc` an `Int64` instead of a `UInt64`?

The choice is not AArch64-specific: `MachineState` is defined once in
`Kraken/Layout.lean` and shared by X64 and AArch64, as is
`Executable.startAddr : Int64`.  The Kraken sources give no rationale;
`Layout.start` even carries the comment `NOTE: Why is 'start' a 'Int64'?`.

Likely reason: all *code* address arithmetic in Kraken is done in
`Int64`.

- Labels resolve to `Int64` (`Labels.label? : Label → Option Int64`).
- Constant expressions (`ConstExpr.interp!`) evaluate to `Int64`.
- Branch targets are `p.lower + imm`, with `imm : Int64` a signed
  PC-relative offset (`ConstExpr.evalBranchTarget`).
- Instruction address ranges are `Std.Rco Int64`, including the one
  checked before a fetch (`Effects.require_exec_access`).

*Data* addresses, by contrast, are unsigned:

- Memory is `DataMem := Mem 64`, a map from `BitVec 64` to bytes
  (`Kraken/Mem.lean`), and `MachineData.load`/`store` take
  `addr : BitVec 64`.
- Read and write access checks (`require_read_access`,
  `require_write_access`) use `Std.Rco AddressBound`, where
  `AddressBound := Fin (UInt64.size + 1)` (`Kraken/Effects.lean`), so a
  range can end exactly at 2^64.

Since displacements are signed on both architectures, a signed PC makes
`pc + offset` conversion-free.  Bitwise nothing changes: `Int64` and
`UInt64` share the same two's-complement representation and wrapping
addition.

Cost: registers and data addresses are `UInt64` / `BitVec 64`, so any
transfer between a register and the PC needs a conversion: `br`, `blr`
and `ret` use `Int64.ofInt (….signed)`, and `bl`/`blr` write the link
register with `BitVec.ofInt 64 (Int64.toInt p.upper)`.  Specs also
state PC equations in `Int64` (e.g. `s'.pc = ….addrOf n`).  For
example, `branch_spec` in `Bignum/Arm/Tutorial/Branch.lean` states its
precondition as `d.regs.X30.toBitVec = ra.toBitVec`, and its proof
converts the `ret` target back with `Int64.toBitVec_inj`.

## Is the first comment in `sequence_mc` (`arm/tutorial/sequence.ml`) wrong?

Yes.  Line 43 of `sequence.ml` reads

```ocaml
word 0x21; word 0x00; word 0x00; word 0x8b; // add x2, x1, x0
```

but the little-endian word `0x8b000021` encodes `add x1, x1, x0`
(Rd = 1, Rn = 1, Rm = 0).  The disassembly at the top of the file and
`arm/tutorial/sequence.S` both say `add x1, x1, x0`, and the spec
(`X1 = (a + b) * 2`) only holds for that instruction, so only the
comment is wrong.  The Lean port loads `sequence.S` and is unaffected.

## Does Kraken model s2n-bignum's microarchitectural `events`?

No.  In s2n-bignum, the ARM state has an `events` component, a list to
which instructions such as branches and memory accesses append
observable events (e.g. `EventJump (pc, target, taken)`).  Specs
mention it in the frame (`MAYCHANGE [events]`) and some theorems are
about it.  Kraken's `MachineState` holds only `MachineData` (registers,
flags, memory) and the PC, with no event trace.

Consequences for the port:

- `MAYCHANGE [events]` in a frame is dropped.
- Theorems about `events` cannot be stated.  For example,
  `BRANCH_NEXT_EVENT` in `arm/tutorial/branch.ml` is not ported; see
  the comment at the end of `Bignum/Arm/Tutorial/Branch.lean`.

## Which lemmas does the port need that Kraken lacks?

These live in `Bignum/Lemmas.lean` and are candidates for upstreaming
to Kraken:

- `effects_all_ite`: splits `Effects.All` over a symbolic `if`, as
  needed after a conditional branch.  Kraken has the same lemma in
  `Kraken/AArch64/Examples/P256Beeu/Proof.lean`, but it is private to
  that module.
- `carry_iff`: Kraken's C flag after `a - b`
  (`res.unsigned == val1.unsigned - val2.unsigned`) holds iff `b ≤ a`.
  Lean core only has the one-way `BitVec.toNat_sub_of_le` and
  `BitVec.usubOverflow`, which Kraken's flag is not stated in terms of.
