# mo-218348: Finite-field polynomial coefficients

**Verified solution.** False: in F_67, nineteen distinct elements of exact order 33 have a product of linear factors whose coefficient of X^13 is zero.

[Original question](https://mathoverflow.net/questions/218348). Solver: `solver_01`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
