# Agent instructions for `lean/`

This directory is a Lean 4 + Kraken port of s2n-bignum's HOL Light
programs and proofs.  The HOL Light sources in the parent repository
are the reference: each Lean file restates an existing HOL Light
artifact; it does not invent new specifications.

## Current scope

Only the ARM tutorial examples in `../arm/tutorial` are being ported.
`../arm/tutorial/<name>.ml` (with `<name>.S`) maps to
`Bignum/Arm/Tutorial/<Name>.lean`.  Keep the table in `README.md` up
to date.

## Porting rules

- Keep each Lean theorem equivalent to its HOL Light counterpart:
  same preconditions, postconditions and frame (`MAYCHANGE`).
- Give each HOL Light specification notion a Lean counterpart in
  `Bignum/Basic.lean`, named in Lean style (`MAYCHANGE` → `MayChange`),
  with a docstring that names the HOL Light original.
- Put general helper lemmas (e.g. missing from Lean or Kraken) in
  `Bignum/Lemmas.lean`.
- When the Lean statement must differ (e.g. a dropped conjunct, or
  something Kraken does not model), say so in a comment at that point.
- Do not edit HOL Light files outside `lean/`, or Kraken under
  `.lake/packages`.  The one exception is adding a missing
  `../arm/tutorial/<name>.S`, and only when asked.

## Conventions

- File header: `module`, `import Bignum.Basic` (plus
  `import Bignum.Lemmas` if needed), then
  `open Kraken (WellFormedLayout)` and `open Kraken.AArch64`, then
  `namespace Bignum.Arm.Tutorial`.
- Load programs with `include_aarch64 "../arm/tutorial/<name>.S"`, and
  copy the assembly into a comment above the definition, preceded by a
  one-line description of what the program does.
- State specs with `FragmentSpec`, or with `CallSpec` when the program
  exits through `ret`.
- Prefer `bv_omega` (or `omega`, `grind`) to `bv_decide`, which adds
  native-code axioms.
- Lines are at most 76 characters.

## Checking work

- `lake build` must pass with no `sorry` in finished proofs.
- Record questions about Kraken's design, unavoidable differences from
  HOL Light, and problems found in the HOL Light sources in
  `QUESTIONS.md`.
