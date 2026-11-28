# Ten non-OEIS problems — proof collection

Work in progress. This branch preserves complete Lean solutions as they are checked; the final report will list all ten and their precise scope. The source problems are from MathOverflow and Mathematics Stack Exchange.

These standalone files contain complete proofs. Separate statement files for Left to Solve use the placeholder required by its statement-review workflow; they are not counted as completed proofs.

## Environment

Lean 4.33.1; Mathlib v4.33.1; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Compile the standalone files with `lake env lean` in that environment. Axiom reports must contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Publication

The first statement review is [PR 20342](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20342). Further upstream submissions are waiting for a slot under the account-wide ten-lease cap. The complete mathematical proofs are preserved here independently of the upstream review queue.
