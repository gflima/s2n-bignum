# Questions

## Why is `MachineState.pc` an `Int64` instead of a `UInt64`?

The choice is not AArch64-specific: `MachineState` is defined once in
`Kraken/Layout.lean` and shared by X64 and AArch64, as is
`Executable.startAddr : Int64`.  The Kraken sources give no rationale;
`Layout.start` even carries the comment `NOTE: Why is 'start' a 'Int64'?`.

Likely reason: all address arithmetic in Kraken is done in `Int64`.

- Labels resolve to `Int64` (`Labels.label? : Label → Option Int64`).
- Constant expressions (`ConstExpr.interp!`) evaluate to `Int64`.
- Branch targets are `p.lower + imm`, with `imm : Int64` a signed
  PC-relative offset (`ConstExpr.evalBranchTarget`); instruction address
  ranges are `Std.Rco Int64`.

Since displacements are signed on both architectures, a signed PC makes
`pc + offset` conversion-free.  Bitwise nothing changes: `Int64` and
`UInt64` share the same two's-complement representation and wrapping
addition.

Cost: registers and memory addresses are `UInt64` / `BitVec 64`, so any
transfer between a register and the PC (`br`/`ret`, `adr`, the link
register in `bl`) needs a conversion, and specs state PC equations in
`Int64` (e.g. `s'.pc = ….addrOf n`).
