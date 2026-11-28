# MO 72143: inverse-vector data does not determine a shifted inverse

Source: [The action of the inverse of a shifted matrix on a vector](https://mathoverflow.net/questions/72143/the-action-of-the-inverse-of-a-shifted-matrix-on-a-vector), MathOverflow, Eugene, 5 August 2011. Robert Israel's answer explains why the information is insufficient in general. This is a formalization of settled mathematics, not an open-conjecture claim or an OEIS problem.

## Exact scope

The formal claim quantifies over every positive dimension, every pair of complex square matrices A and B, every vector v, and every complex shift α. It assumes that A, B, A+αI, and B+αI are invertible. It asks whether equality A⁻¹v=B⁻¹v forces equality (A+αI)⁻¹v=(B+αI)⁻¹v.

This expresses determination from the supplied data alone: two matrices compatible with the same v, u=A⁻¹v, and α must give the same output if that output is determined by the data. A single pair with distinct outputs disproves determination in general. The unknown u is represented by equality of the inverse-vector actions; no extra hypothesis about it is imposed.

The Lean definitions use `Matrix`, its genuine nonsingular inverse, `mulVec`, and `IsUnit`. For square matrices over the complex field, `IsUnit` states actual matrix invertibility. Every required invertibility proof is derived from an explicitly checked inverse-product identity.

## Counterexample

Take α=1, v=(1,0), and

\[
A=\begin{pmatrix}0&1\\2&0\end{pmatrix},\qquad
B=\begin{pmatrix}2&1\\2&0\end{pmatrix}.
\]

Their inverses are

\[
A^{-1}=\begin{pmatrix}0&1/2\\1&0\end{pmatrix},\qquad
B^{-1}=\begin{pmatrix}0&1/2\\1&-1\end{pmatrix}.
\]

Consequently, A⁻¹v=B⁻¹v=(0,1). After shifting,

\[
(A+I)^{-1}=\begin{pmatrix}-1&1\\2&-1\end{pmatrix},\qquad
(B+I)^{-1}=\begin{pmatrix}1&-1\\-2&3\end{pmatrix}.
\]

The outputs are (-1,2) and (1,-2), respectively, and differ already in the first coordinate. The proof verifies all four inverse-product identities, identifies the actual inverses by uniqueness, computes the vector actions, and derives the contradiction. It does not assume the proposed inverse formulas.

## Files and validation

Both the standalone proof and the exact statement/proof adapter compiled successfully with exit code 0. Both axiom audits returned exactly `[propext, Classical.choice, Quot.sound]`. Both official static gates passed without errors. The exact adapter check took 142.247 seconds under concurrent runtime load.

- `Standalone.lean`: complete independent disproof with no unfinished declarations.
- `Audit.lean`: the same proof followed by an axiom audit.
- `statements/mo-72143.lean`: faithful universal determination claim with the protocol's single statement placeholder.
- `proofs/mo-72143.lean`: exact `OMA.disproof : ¬ (type_of% @OMA.S_mo_72143.main)`.
- `ExactCheck.lean`: the statement and actual submission proof in one verification fixture.
- `standalone-check.log`, `exact-check.log`, `lint-statements.json`, `lint-proofs.json`, and `verification.json`: verification evidence.

Runtime: Lean 4.33.1 and the Mathlib cache associated with formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No dependency overlay, cache modification, or source compatibility patch is required.

Independent reproduction in this workspace:

```sh
python /workspace/scratch/1f5489b91966/check_fast.py -j8 \
  /workspace/scratch/1f5489b91966/agents/08/ExactCheck.lean
```

The statement fixture intentionally contains the prescribed placeholder in `main`. The final disproof uses only its type; its axiom audit must contain no `sorryAx`. No external submission was made by solver08; parent publication is separate from local verification.
