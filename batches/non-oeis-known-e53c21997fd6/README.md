# Ten known non-OEIS problems — 28 November 2026

Work in progress for Ethan Taubman. Target: ten distinct problems with documented known answers, each with a complete Lean proof and an independent axiom audit.

## Verified so far

- [MO 258111](https://mathoverflow.net/questions/258111): [complete proof](verified/mo-258111.lean), [reasoning and attribution](explanations/mo-258111.md). No positive definite solution to the given matrix equation exists. Root independently recompiled the proof.

## Verification and status

Lean 4.33.1, using the existing project Mathlib revision. The solution is accepted by the Lean kernel and depends only on `propext`, `Classical.choice`, and `Quot.sound`. This is known mathematics formalized in Lean.

The upstream platform currently has no reviewed Lean statement for this target. Publication here does not imply upstream acceptance or credit. The account-wide ten-lease limit was reached when this batch attempted to claim a submission slot. No other run's leases were altered.

Two independently checked proofs, MO 103292 and MO 92798, overlap existing upstream submissions and are excluded from the primary ten. Replacement targets are being solved.
