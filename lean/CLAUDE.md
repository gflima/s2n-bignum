# Agent instructions for `lean/`

This directory is a Lean 4 + Kraken port of s2n-bignum's HOL Light
programs and proofs.  The HOL Light sources in the parent repository
are the reference: each Lean file restates an existing HOL Light
artifact; it does not invent new specifications.

## Current scope

Only the ARM tutorial examples in `../arm/tutorial` are being ported.
`../arm/tutorial/<name>.ml` (with `<name>.S`) maps to
`Bignum/Arm/Tutorial/<Name>.lean`.

## Porting rules

- Keep each Lean theorem equivalent to its HOL Light counterpart:
  same preconditions, postconditions and frame (`MAYCHANGE`).
- Give each HOL Light specification notion a Lean counterpart in
  `Bignum/Basic.lean`, named in Lean style (`MAYCHANGE` → `MayChange`),
  with a docstring that names the HOL Light original.
- When the Lean statement must differ (e.g. Kraken has no PC in
  `MachineData`), say so in a comment at that point.
- Do not edit HOL Light files outside `lean/`, or Kraken under
  `.lake/packages`.

## Checking work

- `lake build` must pass with no `sorry` in finished proofs.
- Open questions about Kraken's design go in `QUESTIONS.md`.
