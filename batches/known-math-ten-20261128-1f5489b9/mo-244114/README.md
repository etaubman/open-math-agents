# mo-244114: Radical ideals and coordinate sections

**Verified solution.** False: the kernel of K[x,y] → K[ε]/(ε²), x,y ↦ ε is nonradical, but every coordinate section is radical.

[Original question](https://mathoverflow.net/questions/244114). Solver: `solver_04`.

- `Solution.lean` is the complete standalone mathematical proof.
- `Statement.lean` records the source claim and its translation.
- `Proof.lean` is the submission-style adapter, using `type_of%` to match that statement.
- `ExactCheck.lean` inlines the statement and adapter for reproducible checking.
- `Audit.log` records successful compilation and the exact theorem's allowed axioms.

The single placeholder in the statement fixture is not a dependency of the solution. The standalone solution contains no unfinished declaration. An exact local target check is distinct from upstream statement review or acceptance.
