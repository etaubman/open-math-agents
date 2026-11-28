# Ten known non-OEIS problems — 28 November 2026

**Complete: 10 distinct problems, solved by 10 distinct subagents and independently Lean-checked by the coordinating agent.** The agents ran in batches within the concurrency limit. Every result has a documented pre-existing mathematical solution.

The deliverable includes the complete Lean proof and a complete English explanation for each selected assertion, plus source attribution, theorem names, SHA-256 hashes, runtime pins, and verification records.

## Results

| Agent | Problem | Result | Checked proof | Explanation |
| --- | --- | --- | --- | --- |
| 1 | [mo-258111](https://mathoverflow.net/questions/258111/when-does-this-linear-matrix-equation-have-a-unique-symmetric-positive-definite) | Trace of a commutator is zero, while the other terms force positive trace. | [Lean](verified/mo-258111.lean) | [Reasoning](explanations/mo-258111.md) |
| 2 | [mo-67775](https://mathoverflow.net/questions/67775/non-singularity-of-a-quadratic-matrix) | Six integer vectors (1,t,t²) have every triple independent but quadratically dependent images. | [Lean](verified/mo-67775.lean) | [Reasoning](explanations/mo-67775.md) |
| 3 | [mo-239951](https://mathoverflow.net/questions/239951/lower-bound-for-smallest-eigenvalue-of-symmetric-doubly-stochastic-metropolis-ha) | The connected graph K₄,₄ yields eigenvalue −3/5, below the proposed −1/2. | [Lean](verified/mo-239951.lean) | [Reasoning](explanations/mo-239951.md) |
| 4 | [mo-225964](https://mathoverflow.net/questions/225964/when-is-the-equalizer-of-group-homomorphisms-a-normal-subgroup) | The equalizer is normal exactly when all discrepancy elements centralize its image. | [Lean](verified/mo-225964.lean) | [Reasoning](explanations/mo-225964.md) |
| 5 | [mo-40121](https://mathoverflow.net/questions/40121/strict-ordering-on-natural-numbers) | Proves membership irreflexivity, asymmetry and transitivity, with an explicit recursive-order bridge. | [Lean](verified/mo-40121.lean) | [Reasoning](explanations/mo-40121.md) |
| 6 | [mo-370909](https://mathoverflow.net/questions/370909/an-elementary-inequality) | Proves the entropy bound for every real p>1, including infinite moments; derives integrability in the finite case. | [Lean](verified/mo-370909.lean) | [Reasoning](explanations/mo-370909.md) |
| 7 | [mo-336099](https://mathoverflow.net/questions/336099/hadamard-ell-p-sum-of-two-symmetric-positive-semidefinite-matrices-follow-up) | Two 4×4 correlation matrices give output quadratic form 4√2−8<0. | [Lean](verified/mo-336099.lean) | [Reasoning](explanations/mo-336099.md) |
| 8 | [mo-474394](https://mathoverflow.net/questions/474394/proper-latin-sub-squares-of-generalized-latin-squares) | A 6×6 square has each of three symbols twice per row and column but no 3×3 Latin subsquare. | [Lean](verified/mo-474394.lean) | [Reasoning](explanations/mo-474394.md) |
| 9 | [mo-254890](https://mathoverflow.net/questions/254890/is-the-following-inequality-true-for-the-norm-of-moore-penrose-pseudoinverses) | If ‖I−L‖₂<1, then ‖L⁺‖₂≤1/(1−‖I−L‖₂), with no invertibility assumption. | [Lean](verified/mo-254890.lean) | [Reasoning](explanations/mo-254890.md) |
| 10 | [mo-90741](https://mathoverflow.net/questions/90741/inequality-with-stirlings-numbers-of-the-second-kind) | Proves S(n,k−1)S(n,k+1)≤S(n,k)² for every row and column, with the zero-index convention explicit. | [Lean](verified/mo-90741.lean) | [Reasoning](explanations/mo-90741.md) |

## Verification

All ten complete proofs were compiled independently by the coordinating agent after the solver's check. All final compiler processes exited 0. The theorem axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound` (some use just the first and last). The standalone proof files contain no proof holes, added axioms, native decision procedures, or unsafe declarations. Finite enumeration in MO 474394 uses kernel-checked `decide`.

Definitions and quantifiers were reviewed against the original sources. Exact assertions, proof methods, and qualifications are documented in the explanations. MO 67775 refutes the explicitly asked general-position sufficiency assertion; it does not classify all sufficient conditions mentioned in the broader discussion. MO 370909 covers infinite moments and separately derives the real-integral result in the finite case. MO 90741 uses recurrence induction; the source author's preference for avoiding induction is disclosed.

Runtime: Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. See [runtime metadata](verification/runtime.json) and [machine-readable results](RESULTS.json). To reproduce, run `lake env lean -j1 /absolute/path/to/verified/FILE.lean` from a matching Mathlib-enabled checkout with its dependencies built.

For MO 40121, two missing precompiled ZFC modules were built from unchanged pinned Mathlib sources in a private cache. The [source-hash audit](verification/mo-40121-runtime-source-audit.json) records their provenance; shared runtime sources were not changed.

## Known mathematical sources

| Problem | Prior resolution |
| --- | --- |
| [mo-258111](https://mathoverflow.net/questions/258111/when-does-this-linear-matrix-equation-have-a-unique-symmetric-positive-definite) | Andreas Thom, 2016/2017 |
| [mo-67775](https://mathoverflow.net/questions/67775/non-singularity-of-a-quadratic-matrix) | Torsten Ekedahl, 2011 |
| [mo-239951](https://mathoverflow.net/questions/239951/lower-bound-for-smallest-eigenvalue-of-symmetric-doubly-stochastic-metropolis-ha) | Koen, 2016 |
| [mo-225964](https://mathoverflow.net/questions/225964/when-is-the-equalizer-of-group-homomorphisms-a-normal-subgroup) | Geoff Robinson, 2015 |
| [mo-40121](https://mathoverflow.net/questions/40121/strict-ordering-on-natural-numbers) | Peter LeFanu Lumsdaine, 2010 |
| [mo-370909](https://mathoverflow.net/questions/370909/an-elementary-inequality) | Giorgio Metafune, 2020 |
| [mo-336099](https://mathoverflow.net/questions/336099/hadamard-ell-p-sum-of-two-symmetric-positive-semidefinite-matrices-follow-up) | fedja, 2019 |
| [mo-474394](https://mathoverflow.net/questions/474394/proper-latin-sub-squares-of-generalized-latin-squares) | Ian Wanless, corrected 2024 |
| [mo-254890](https://mathoverflow.net/questions/254890/is-the-following-inequality-true-for-the-norm-of-moore-penrose-pseudoinverses) | Fedor Petrov, 2016 |
| [mo-90741](https://mathoverflow.net/questions/90741/inequality-with-stirlings-numbers-of-the-second-kind) | Classical result; Sibuya (1988), Corollary 3.2 |

For the Stirling-number theorem, see also [Sibuya (1988), Corollary 3.2, page 700](https://www.ism.ac.jp/editsec/aism/pdf/040_4_0693.pdf). The other results are documented in the original MathOverflow answers or comments, as detailed in each explanation.

## Upstream status

These proofs are published in this fork. **Zero upstream accepted proofs or new open-problem solutions are claimed for this batch.** These formalizations still require upstream statement review before platform proof credit. The claim attempt hit the account-wide ten-lease limit; no other run's leases were changed.

MO 103292 and MO 92798 were independently checked but found to overlap existing upstream submissions (#20685 and #14227). They are excluded from the primary ten and replaced with MO 67775 and MO 239951.

## Completion

Exactly ten primary results are included. All ten solver tasks and all ten independent verification checks are complete.
