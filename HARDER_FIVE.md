# Left to Solve · Five harder problems

Requested by Ethan on 28 November 2026 as a separate, bounded batch alongside Hydra 50. Exact-title upstream PR searches across open and closed PRs returned no prior submissions for these five at selection time. All five are submitted, with their complete proofs published at the fixed commits below. No active leases remain for this batch; do not duplicate these submissions in another coordinator's queue.

## Progress

All five complete proofs have passed the pinned Lean kernel and are published. All five statement-review PRs are open; official acceptance remains pending. This completes the requested five-problem batch at the checked-proof and statement-submission stage.

| Problem | Mathematical result | Complete checked proof | Upstream statement review |
| --- | --- | --- | --- |
| [A329479](https://oeis.org/A329479) | Eighth-order recurrence for binary-coefficient polynomials divisible by three at every integer; proved from a finite residue transfer operator. | [Published](https://github.com/etaubman/open-math-agents/blob/40542049bd817585ee57c4cde4747b0f53043216/verified/oeis-a329479.lean) | [#20370](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20370), open |
| [A322844](https://oeis.org/A322844) | Closed formula for the serpentine matrix's principal two-minor sum; all higher exterior traces vanish by rank at most two. | [Published](https://github.com/etaubman/open-math-agents/blob/2f09feca146fbb2e9d819d1b9362cb59337eb490/verified/oeis-a322844.lean) | [#20251](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20251), open |
| [A333299](https://oeis.org/A333299) | Generating function and recurrence for canonical Rubik quarter-turn words, counted from the twelve actual moves. | [Published](https://github.com/etaubman/open-math-agents/blob/da3d1e8ac437da2b3d7f3aee139aea7cc3e80255/verified/oeis-a333299.lean) | [#20371](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20371), open |
| [A326034](https://oeis.org/A326034) | Classification of knapsack partitions with largest part three, exact generating function, and period six from index eight. | [Published](https://github.com/etaubman/open-math-agents/blob/57b5b875a487a22cf70c53621f86e2309b448dbc/verified/oeis-a326034.lean) | [#20386](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20386), open |
| [A227259](https://oeis.org/A227259) | Distinct threshold images of sorted binary arrays equal ternary words of digit sum at most four; exact rational generating function proved through a certified array-language automaton. | [Published](https://github.com/etaubman/open-math-agents/blob/003821fe2a6778c0dd8c89a497ad3c609f96dc44/verified/oeis-a227259.lean) | [#20481](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20481), open |

A333299's formulas were conjectured by Colin Barker (2020) and confirmed by Ben Whitmore (2024). A326034's periodic pattern was recorded by Fausto A. C. Cariboni (2021), and its generating function by Vladeta Jovovic (November 12, 2026). These are formalizations of known results, not claims of new discovery.

## Verification contract

Use the original combinatorial and algebraic definitions; never define a sequence by the formula being proved. Each of the five published proofs compiles on the project-pinned Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 with autoImplicit=false. Every main theorem's axiom audit lists only propext, Classical.choice, and Quot.sound. No proof contains a sorry or a custom axiom.

All five statement files pass tools/lint.py and compile with exactly the one intended main placeholder. These entries lack approved Lean statements, so their complete proofs are published separately in this fork while the upstream statement-only PRs undergo the required human review. A checked, published proof is distinct from official project acceptance.

A329479's recurrence begins at index nine, so all eight predecessor indices respect the source's offset one. A333299 counts canonical move sequences, not distinct cube positions. A227259 counts distinct output arrays, not the number of their raw parents; its source generating function omits the natural auxiliary value at index zero. The literal raw-array-to-automaton equivalence has a separate clean axiom audit.

## Environment

Pinned formal-conjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The authorized download budget remains ten GB; no paid compute is enabled. Worker files are maintained separately to avoid conflicts with Hydra 50.

Updated: 28 November 2026, 05:03 UTC.
