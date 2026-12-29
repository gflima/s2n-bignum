# bignum

This directory contains a port of s2n-bignum code and proofs from HOL
Light to Lean 4, using [Kraken](https://github.com/AeneasVerif/kraken)
for the machine semantics and symbolic execution.

## Scope

Initially, the port covers the ARM tutorial examples in
[`arm/tutorial`](../arm/tutorial).  For each example, a file under
`Bignum/Arm/Tutorial` loads the same assembly file (`<name>.S`) as a
Kraken program and restates its HOL Light correctness proof as an
equivalent Lean theorem.

| HOL Light (`arm/tutorial`) | Lean (`Bignum/Arm/Tutorial`) | Status  |
|----------------------------|------------------------------|---------|
| `simple.ml`                | `Simple.lean`                | done    |
| `swap.ml`                  | `Swap.lean`                  | done    |
| `sequence.ml`              | `Sequence.lean`              | done    |
| `branch.ml`                | `Branch.lean`                | partial |
| others                     |                              | to do   |

`branch.ml`'s `BRANCH_NEXT_EVENT` is not ported, since Kraken does not
model microarchitectural events (see `QUESTIONS.md`).

## Building

```sh
lake build
```
