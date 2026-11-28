# mo-69411: Real parts of polynomial roots

**Verified solution.** Every root z of a nonzero real polynomial satisfies Re(z) ≤ 1 + max_(i<n) |a_i| / |a_n|, by the Cauchy bound.

[Original question](https://mathoverflow.net/questions/69411). Solver: `solver_03`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
