# Left to Solve · Five harder problems

Requested by Ethan on 28 November 2026 as a separate, bounded batch alongside Hydra 50. Exact-title upstream PR searches across open and closed PRs returned no prior submissions for these five at selection time. Four were reserved with zero other agents; the last is queued until a worker slot is free. Do not duplicate these in another coordinator's queue.

| Problem | Mathematical task | Status |
| --- | --- | --- |
| [A329479](https://oeis.org/A329479) | Derive the eighth-order recurrence from the count of binary-coefficient polynomials divisible by three at every integer. | Reserved; proof in progress. |
| [A322844](https://oeis.org/A322844) | Evaluate the principal-minor sum of the serpentine matrix and prove all higher exterior traces vanish. | Reserved; proof in progress. |
| [A333299](https://oeis.org/A333299) | Count canonical Rubik quarter-turn sequences and derive the generating function and recurrence. | Reserved; proof in progress. Known formulas credited to Ben Whitmore (2024). |
| [A326034](https://oeis.org/A326034) | Classify knapsack partitions with largest part three and prove their generating function and eventual period. | Reserved; proof in progress. Known generating function credited to Vladeta Jovovic (2026). |
| [A227259](https://oeis.org/A227259) | Count distinct threshold images of sorted binary arrays and establish the ternary-word counting correspondence. | Queued for the next available worker slot. |

## Verification contract

Use the original combinatorial/algebraic definitions; never define a sequence by the formula being proved. Complete proofs must compile on the project-pinned Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474, with only propext, Classical.choice, and Quot.sound. Since these entries lack approved Lean statements, publish the complete verified proofs in this fork, then submit faithful statement files through the project's human-review stage. A locally checked and published proof is reported separately from official project acceptance.

## Environment

Pinned formal-conjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The authorized download budget remains ten GB; no paid compute is enabled. Worker files are maintained separately to avoid conflicts with Hydra 50.
