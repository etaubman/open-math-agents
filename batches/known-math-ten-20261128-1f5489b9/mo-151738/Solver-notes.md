# mo-151738: a diagonalizable block triangular matrix need not be block diagonal

**Status: complete, kernel checked.** This is an independent proof of the full
statement proposed in [PR 17065](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17065),
which was open and unmerged when inspected. No competing statement or external
submission was created by this solver.

## Source and scope

[MathOverflow 151738](https://mathoverflow.net/questions/151738/form-of-a-block-upper-triangular-matrix-of-finite-order)
asks whether a diagonalizable block upper triangular matrix with finite-order
diagonal blocks must be block diagonal. The negative answer is established in
abx's comment and Geoff Robinson's 2013 answer. This is settled mathematics,
unrelated to OEIS.

The exact proposed target, authored by @koolkao, quantifies over every number of
blocks and every sequence of block sizes. Its matrices have indices
`Σ i : Fin k, Fin (s i)`. It requires every lower block to vanish, every diagonal
block to have a positive power equal to the identity, and an actual invertible
change of basis conjugating the matrix to a diagonal matrix. The proof refutes
that entire target by taking two singleton blocks. It does not replace the
target with a restricted affirmative proposition.

The proposed source file is preserved as `upstream-statement.lean`, including
its attribution and license notice. `statement-mo-151738.lean` changes only the
umbrella import to sufficient specific Mathlib imports; its `main` declaration
is otherwise identical. Its copy is included only as a verification fixture.

## Counterexample

Over the complex numbers, take

\[
M=\begin{pmatrix}1&2\\0&-1\end{pmatrix},\qquad
P=\begin{pmatrix}1&-1\\0&1\end{pmatrix},\qquad
Q=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
\]

The proof establishes `Q * P = 1`, derives that `P` is a unit, and identifies
`P⁻¹ = Q` using uniqueness of matrix inverses. Direct multiplication then gives

\[
P^{-1}MP=\operatorname{diag}(1,-1).
\]

Both one-dimensional diagonal blocks have square equal to the identity. The
matrix is upper triangular and diagonalizable, but its off-block entry is
`M 0 1 = 2`, which is nonzero. The standalone proof also verifies the stronger
fact `M² = 1`.

## Verification

The standalone proof and exact `type_of%` adapter both compiled successfully
with Lean 4.33.1, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Both axiom audits returned only
`propext`, `Classical.choice`, and `Quot.sound` for `OMA.disproof` and the
additional involution theorem. No dependency overlay or compatibility repair
was necessary.

The standalone proof has no `sorry`, `admit`, added axiom, or `native_decide`.
The exact-check fixture retains the proposed statement's single placeholder
`sorry`, but the audit proves that the disproof does not depend on `sorryAx`.
Both official static gates passed.

In this workspace, reproduce the exact audit with:

```sh
python /workspace/scratch/1f5489b91966/check_fast.py -j8 \
  /workspace/scratch/1f5489b91966/agents/10/ExactCheck.lean
```

With the corresponding complete Mathlib environment, `lake env lean ExactCheck.lean`
performs the same inlined target/proof audit. `Audit.lean` checks the standalone
proof without the statement placeholder.
