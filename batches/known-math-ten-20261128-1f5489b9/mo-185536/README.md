# mo-185536: Exponential on self-adjoint elements

**Verified solution.** True: the continuous-functional-calculus logarithm is a left inverse of the exponential on self-adjoint elements. A nonunital extension is included.

[Original question](https://mathoverflow.net/questions/185536). Solver: `solver_05`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
