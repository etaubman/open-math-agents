# mo-281977: One-sided Harnack inequality

**Verified solution.** False for a constant uniform over positive Poisson solutions. Shifted positive quadratics have Laplacian one but violate any proposed positive constant.

[Original question](https://mathoverflow.net/questions/281977). Solver: `solver_07`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
