# mo-308189 — An inequality with rotation

## Result

The proposed universal inequality is false. This is established mathematics: Willie Wong already refuted it in a September 2018 comment on the [original MathOverflow question](https://mathoverflow.net/questions/308189/an-inequality-with-rotation). The present formalization uses a particularly simple explicit instance of the same linear-polynomial construction. It is not an OEIS problem or an unresolved conjecture.

Take

\[
P(z)=z+2,\qquad \alpha=1,\qquad z=-1.
\]

The polynomial has degree one and its only zero is \( -2 \), so it has no zeros in the open unit disc. Its maximum modulus on the unit circle is exactly three: the triangle inequality gives \( |w+2|\le |w|+2=3 \), and equality holds at \(w=1\).

The coefficient multiplying \(P(z)\) in the proposed inequality is

\[
c=1-\frac{|2|-1}{|2|+1}=\frac23.
\]

At the chosen point, \(P(-1)=1\) and \(P'(-1)=1\). Consequently, the left side is

\[
\left|-1-1-\frac23\right|=\frac83,
\]

whereas the right side is \(\frac23\cdot3=2\). Since \(8/3>2\), the inequality fails.

## Formal statement and fidelity

The target quantifies over every complex polynomial of positive natural degree, every unit complex rotation, and every point on the unit circle. The root exclusion is the full condition that every point of modulus less than one has nonzero polynomial evaluation. The degree and the constant coefficient in the factor come directly from the polynomial.

The circle maximum is defined by `sSup` of the actual set of attained moduli. The proof establishes that three belongs to this set and bounds every member above, then identifies the supremum. Thus the maximum is proved, not inserted as an unchecked assumption. The exact original universal assertion is refuted through `type_of%` of its statement declaration.

## Files

- `Standalone.lean`: complete standalone disproof, without unfinished declarations.
- `statements/mo-308189.lean`: source-faithful target for statement review.
- `proofs/mo-308189.lean`: exact-target proof adapter.
- `ExactCheck.lean`: statement fixture, proof adapter and axiom checks.
- `exact-check.log`: exact compiler and axiom output.
- `lint-statements.json`, `lint-proofs.json`: official static gates.
- `verification.json`: final verification status and file hashes.

The statement fixture intentionally retains the single statement placeholder required by the external submission protocol. The proof never uses that declaration as a premise; its axiom audit must exclude `sorryAx`.

## Verified outcome

The standalone check and exact-target check both exited zero. The exact-target audit completed in 1.95 seconds and reported only `propext`, `Classical.choice`, and `Quot.sound` for both the disproof and the maximum-modulus certificate. Both official static gates returned `ok: true` with no errors.

## Reproduce locally

The runtime is Lean 4.33.1 with formal-conjectures pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python /workspace/scratch/1f5489b91966/check_fast.py -j8 /workspace/scratch/1f5489b91966/agents/06/ExactCheck.lean
```

No new Mathlib cache objects or shared runtime changes were needed. Publication is handled by the parent agent.
