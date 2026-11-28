# mo-72143: Shifted matrix inverse information

**Verified solution.** False: two explicit invertible 2×2 complex matrices have the same A⁻¹v but different (A+I)⁻¹v; all four inverses are certified.

[Original question](https://mathoverflow.net/questions/72143). Solver: `solver_08`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
