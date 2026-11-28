# mo-258600: Surjections on general linear groups

**Verified solution.** False: diag(2,1) over Z/5Z cannot lift to GL₂(Z), since its determinant is neither 1 nor −1 modulo 5.

[Original question](https://mathoverflow.net/questions/258600). Solver: `solver_09`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
