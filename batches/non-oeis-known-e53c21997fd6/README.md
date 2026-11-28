# Ten known non-OEIS problems — 28 November 2026

**Work in progress: 5 of 10 primary results complete and independently Lean-checked.** This batch is for Ethan Taubman. Every selected problem has a documented pre-existing answer; this is formal verification of known mathematics.

## Completed results

| Problem | Result | Checked proof | Explanation |
| --- | --- | --- | --- |
| [mo-258111](https://mathoverflow.net/questions/258111) | Trace of a commutator is zero, while the other terms force positive trace. | [Lean](verified/mo-258111.lean) | [Reasoning](explanations/mo-258111.md) |
| [mo-67775](https://mathoverflow.net/questions/67775) | Six integer vectors (1,t,t²) have every triple independent but quadratically dependent images. | [Lean](verified/mo-67775.lean) | [Reasoning](explanations/mo-67775.md) |
| [mo-239951](https://mathoverflow.net/questions/239951) | The connected graph K₄,₄ yields eigenvalue −3/5, below the proposed −1/2. | [Lean](verified/mo-239951.lean) | [Reasoning](explanations/mo-239951.md) |
| [mo-225964](https://mathoverflow.net/questions/225964) | The equalizer is normal exactly when all discrepancy elements centralize its image. | [Lean](verified/mo-225964.lean) | [Reasoning](explanations/mo-225964.md) |
| [mo-40121](https://mathoverflow.net/questions/40121) | Proves membership irreflexivity, asymmetry and transitivity, with an explicit recursive-order bridge. | [Lean](verified/mo-40121.lean) | [Reasoning](explanations/mo-40121.md) |

## Verification

All five complete proofs were compiled independently by the coordinating agent after the solver's check. The theorem axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound` (some use just the first and last). The standalone proof files contain no proof holes. Definitions and quantifiers were reviewed against the original source. The exact assertions and qualifications are documented in the explanations.

Runtime: Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. See [runtime metadata](verification/runtime.json) and [machine-readable results](RESULTS.json). To reproduce, run `lake env lean -j1 /absolute/path/to/verified/FILE.lean` from a matching Mathlib-enabled checkout. The source and full proof of each result are included.

## Upstream status

These problems do not yet have reviewed Lean statements available for this batch's proof submissions. Publication in this fork is separate from upstream acceptance and credit: **zero upstream accepted proofs are claimed for this batch.** The account-wide ten-lease limit was reached when this batch requested a slot. No other run's leases were changed.

MO 103292 and MO 92798 were independently checked but found to overlap existing upstream submissions (#20685 and #14227). They are excluded from the primary ten and replaced with MO 67775 and MO 239951.

## Remaining work

Agents 6–10 are solving five further distinct known results. The batch stops at ten primary verified results.
