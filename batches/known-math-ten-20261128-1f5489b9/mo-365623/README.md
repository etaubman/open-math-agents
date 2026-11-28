# mo-365623: Signed binomial coefficients

**Verified solution.** False for every prime row, already row 3. The explicit successful binary selection in row 35 is also verified.

[Original question](https://mathoverflow.net/questions/365623). Solver: `solver_02`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
