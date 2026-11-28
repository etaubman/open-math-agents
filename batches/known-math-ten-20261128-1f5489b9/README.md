# Ten known, non-OEIS mathematics problems

**10/10 solutions verified.** This batch uses ten distinct solver agents, launched in waves because the session permits three concurrent subagents. Every problem is from MathOverflow and has an established mathematical resolution. None is an OEIS problem, and no open-conjecture breakthrough is claimed.

| Solver | Problem and proof files | Subject | Result |
|---|---|---|---|
| 01 | [mo-218348](mo-218348/README.md) | Finite-field polynomial coefficients | False: in F_67, nineteen distinct elements of exact order 33 have a product of linear factors whose coefficient of X^13 is zero. |
| 02 | [mo-365623](mo-365623/README.md) | Signed binomial coefficients | False for every prime row, already row 3. The explicit successful binary selection in row 35 is also verified. |
| 03 | [mo-69411](mo-69411/README.md) | Real parts of polynomial roots | Every root z of a nonzero real polynomial satisfies Re(z) ≤ 1 + max_(i<n) |a_i| / |a_n|, by the Cauchy bound. |
| 04 | [mo-244114](mo-244114/README.md) | Radical ideals and coordinate sections | False: the kernel of K[x,y] → K[ε]/(ε²), x,y ↦ ε is nonradical, but every coordinate section is radical. |
| 05 | [mo-185536](mo-185536/README.md) | Exponential on self-adjoint elements | True: the continuous-functional-calculus logarithm is a left inverse of the exponential on self-adjoint elements. A nonunital extension is included. |
| 06 | [mo-308189](mo-308189/README.md) | Polynomial rotation inequality | False: P(z)=z+2, α=1, z=−1 gives 8/3 on the left and 2 on the right; the actual unit-circle maximum is 3. |
| 07 | [mo-281977](mo-281977/README.md) | One-sided Harnack inequality | False for a constant uniform over positive Poisson solutions. Shifted positive quadratics have Laplacian one but violate any proposed positive constant. |
| 08 | [mo-72143](mo-72143/README.md) | Shifted matrix inverse information | False: two explicit invertible 2×2 complex matrices have the same A⁻¹v but different (A+I)⁻¹v; all four inverses are certified. |
| 09 | [mo-258600](mo-258600/README.md) | Surjections on general linear groups | False: diag(2,1) over Z/5Z cannot lift to GL₂(Z), since its determinant is neither 1 nor −1 modulo 5. |
| 10 | [mo-151738](mo-151738/README.md) | Finite-order block triangular matrices | False: [[1,2],[0,−1]] is diagonalizable, has square I and finite-order diagonal blocks, but has a nonzero off-diagonal entry. |

## What was checked

Each included `ExactCheck.lean` compiled with exit code zero and audited the actual solution/disproof theorem. Every reported dependency set is limited to `propext`, `Classical.choice`, and `Quot.sound`. The proof files contain no `sorry`, `admit`, added axiom, or `native_decide`.

The statement fixtures contain the one placeholder expected by the statement-first submission workflow. The solutions use the **type** of that declaration and never its unproved value; their audits exclude `sorryAx`. The separate `Solution.lean` files contain complete independent proofs. Source-to-statement fidelity was also reviewed, since a kernel can check a formal theorem but cannot decide whether a translation matches an informal question.

Runtime: Lean 4.33.1; formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Against a matching, built Mathlib environment, run `lake env lean path/to/ExactCheck.lean` separately for each problem. The files intentionally reuse the submission theorem names, so do not concatenate them into one Lean module.

## Build repair

The C*-algebra proof required compiling missing Mathlib dependencies in an isolated overlay. One existing proof in `Orientation.eq_or_eq_neg` needed an explicit double-negation step against the available cache. The included patch changes no definition, theorem statement, or assumption. The repaired theorem was itself kernel checked with the same allowed axioms. Shared runtime sources were not modified. All other reconstructed dependency sources were unchanged.

## Publication and prior submissions

These are independent verified solutions. A prepublication GitHub search found earlier submissions for several source IDs. This bundle does not represent ten new accepted Left to Solve problems, ten new leaderboard credits, or ten upstream merges. It preserves the proof work without opening duplicate statement pull requests. Where a pending upstream statement was used, its provenance is recorded in the solver notes.

The complete sources, formal targets, exact audit fixtures, mathematical explanations, and file hashes are included. `manifest.json` records the verified items and their provenance.
