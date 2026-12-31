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

| HOL Light (`arm/tutorial`) | Lean (`Bignum/Arm/Tutorial`)     | Status  |
|----------------------------|----------------------------------|---------|
| [`simple.ml`][simple]      | [`Simple.lean`][Simple.lean]     | done    |
| [`swap.ml`][swap]          | [`Swap.lean`][Swap.lean]         | done    |
| [`sequence.ml`][sequence]  | [`Sequence.lean`][Sequence.lean] | done    |
| [`branch.ml`][branch]      | [`Branch.lean`][Branch.lean]     | partial |
| [`loop.ml`][loop]          | [`Loop.lean`][Loop.lean]         | done    |
| others                     |                                  | to do   |

[simple]: ../arm/tutorial/simple.ml
[swap]: ../arm/tutorial/swap.ml
[sequence]: ../arm/tutorial/sequence.ml
[branch]: ../arm/tutorial/branch.ml
[loop]: ../arm/tutorial/loop.ml
[Simple.lean]: Bignum/Arm/Tutorial/Simple.lean
[Swap.lean]: Bignum/Arm/Tutorial/Swap.lean
[Sequence.lean]: Bignum/Arm/Tutorial/Sequence.lean
[Branch.lean]: Bignum/Arm/Tutorial/Branch.lean
[Loop.lean]: Bignum/Arm/Tutorial/Loop.lean

`branch.ml`'s `BRANCH_NEXT_EVENT` is not ported, since Kraken does not
model microarchitectural events (see `QUESTIONS.md`).

## Building

```sh
lake build
```
