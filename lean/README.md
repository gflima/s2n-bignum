# bignum

This directory contains a port of s2n-bignum code and proofs from HOL
Light to Lean 4, using [Kraken](https://github.com/AeneasVerif/kraken)
for the machine semantics and symbolic execution.

## Scope

Initially, the port covers the ARM tutorial examples in
[`arm/tutorial`](../arm/tutorial).  For each example, the assembly
program and its HOL Light correctness proof are restated as a Kraken
program and an equivalent Lean theorem under `Bignum/Arm/Tutorial`.
HOL Light notions used by the specifications, such as `MAYCHANGE`, get
Lean counterparts in `Bignum/Basic.lean`.

## Building

```sh
lake build
```
