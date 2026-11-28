# mo-308189: Polynomial rotation inequality

**Verified solution.** False: P(z)=z+2, α=1, z=−1 gives 8/3 on the left and 2 on the right; the actual unit-circle maximum is 3.

[Original question](https://mathoverflow.net/questions/308189). Solver: `solver_06`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
