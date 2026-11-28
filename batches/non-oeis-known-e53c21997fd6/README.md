# Ten known non-OEIS problems — 28 November 2026

**Work in progress: 8 of 10 primary results complete and independently Lean-checked.** Exactly ten distinct subagents have been started in batches within the concurrency limit. Every selected problem has a documented pre-existing answer; this is formal verification of known mathematics.

## Completed results

| Agent | Problem | Result | Checked proof | Explanation |
| --- | --- | --- | --- | --- |
| 1 | [mo-258111](https://mathoverflow.net/questions/258111) | Trace of a commutator is zero, while the other terms force positive trace. | [Lean](verified/mo-258111.lean) | [Reasoning](explanations/mo-258111.md) |
| 2 | [mo-67775](https://mathoverflow.net/questions/67775) | Six integer vectors (1,t,t²) have every triple independent but quadratically dependent images. | [Lean](verified/mo-67775.lean) | [Reasoning](explanations/mo-67775.md) |
| 3 | [mo-239951](https://mathoverflow.net/questions/239951) | The connected graph K₄,₄ yields eigenvalue −3/5, below the proposed −1/2. | [Lean](verified/mo-239951.lean) | [Reasoning](explanations/mo-239951.md) |
| 4 | [mo-225964](https://mathoverflow.net/questions/225964) | The equalizer is normal exactly when all discrepancy elements centralize its image. | [Lean](verified/mo-225964.lean) | [Reasoning](explanations/mo-225964.md) |
| 5 | [mo-40121](https://mathoverflow.net/questions/40121) | Proves membership irreflexivity, asymmetry and transitivity, with an explicit recursive-order bridge. | [Lean](verified/mo-40121.lean) | [Reasoning](explanations/mo-40121.md) |
| 6 | [mo-370909](https://mathoverflow.net/questions/370909/an-elementary-inequality) | Proves the entropy bound for every real p>1, including infinite moments; derives integrability in the finite case. | [Lean](verified/mo-370909.lean) | [Reasoning](explanations/mo-370909.md) |
| 7 | [mo-336099](https://mathoverflow.net/questions/336099/hadamard-ell-p-sum-of-two-symmetric-positive-semidefinite-matrices-follow-up) | Two 4×4 correlation matrices give output quadratic form 4√2−8<0. | [Lean](verified/mo-336099.lean) | [Reasoning](explanations/mo-336099.md) |
| 8 | [mo-474394](https://mathoverflow.net/questions/474394/proper-latin-sub-squares-of-generalized-latin-squares) | A 6×6 square has each of three symbols twice per row and column but no 3×3 Latin subsquare. | [Lean](verified/mo-474394.lean) | [Reasoning](explanations/mo-474394.md) |

## Verification

All 8 complete proofs were compiled independently by the coordinating agent after the solver's check. The theorem axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound` (some use just the first and last). The standalone proof files contain no proof holes. Definitions and quantifiers were reviewed against the original source. Exact assertions, proof methods, and qualifications are documented in the explanations.

Runtime: Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. See [runtime metadata](verification/runtime.json) and [machine-readable results](RESULTS.json). To reproduce, run `lake env lean -j1 /absolute/path/to/verified/FILE.lean` from a matching Mathlib-enabled checkout with its dependencies built. The source and full proof of each result are included.

For MO 40121, two missing precompiled ZFC modules were built from unchanged pinned Mathlib sources in a private cache. The [source-hash audit](verification/mo-40121-runtime-source-audit.json) records their provenance; shared runtime sources were not changed.

## Upstream status

These problems do not yet have reviewed Lean statements available for this batch's proof submissions. Publication in this fork is separate from upstream acceptance and credit: **zero upstream accepted proofs are claimed for this batch.** The account-wide ten-lease limit was reached when this batch requested a slot. No other run's leases were changed.

MO 103292 and MO 92798 were independently checked but found to overlap existing upstream submissions (#20685 and #14227). They are excluded from the primary ten and replaced with MO 67775 and MO 239951.

## Remaining work

Agent 9 is proving the pseudoinverse operator-norm bound (MO 254890); agent 10 is proving full Stirling-number log-concavity (MO 90741). The batch stops at ten primary verified results.
