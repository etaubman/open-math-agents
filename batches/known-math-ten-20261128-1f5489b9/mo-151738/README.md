# mo-151738: Finite-order block triangular matrices

**Verified solution.** False: [[1,2],[0,−1]] is diagonalizable, has square I and finite-order diagonal blocks, but has a nonzero off-diagonal entry.

[Original question](https://mathoverflow.net/questions/151738). Solver: `solver_10`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
