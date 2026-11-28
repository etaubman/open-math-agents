# mo-281977 — No uniform one-sided Harnack estimate for Δw=1

Source: https://mathoverflow.net/questions/281977/one-side-harnack-inequality-for-subharmonic-function

This is established mathematics. In the source discussion, the proposed positive argument had a sign error; Mateusz Kwaśnicki's correcting comment gives a quadratic counterexample. The proof here formalizes that negative resolution.

## Exact scope

The target asks for a positive constant, depending on the ambient finite-dimensional real Euclidean space but independent of the function, which gives `C * w 0 ≤ w y` throughout the half-unit ball whenever `w` is C² and positive on the unit ball and has Laplacian one there.

The statement is coordinate-free: it quantifies over all nontrivial finite-dimensional real inner-product spaces. This is the usual Euclidean formulation in every positive dimension. The disproof uses the complex plane with its real inner product, an actual two-dimensional Euclidean space. It therefore does not rely on a dimension-one edge case. The balls use the ordinary Euclidean norm.

The Laplacian is Mathlib's `Laplacian.laplacian`. It is not replaced by an assumed equation or a custom predicate. The proof computes it through Mathlib's orthonormal-basis formula and second Fréchet derivatives.

## Construction

Given any proposed constant `C > 0`, put

    ε = C / 64
    qε(t) = ε + (t - 1/4)² / 2
    wε(z) = qε(Re z)
    y = 1/4.

The function is smooth everywhere, positive everywhere, and has Laplacian one everywhere: the second derivative in the real direction is one, while the second derivative in the imaginary direction is zero. Also `‖y‖ = 1/4 < 1/2`.

Its values are

    wε(0) = C/64 + 1/32
    wε(y) = C/64.

The proposed inequality would give

    C * (C/64 + 1/32) ≤ C/64,

hence `C² + C ≤ 0`, contradicting `C > 0`. Thus no constant independent of `w` can work. Allowing the constant to depend on each individual positive function would be a different statement; this formalization preserves the uniform meaning of Harnack's inequality.

## Files

- `Standalone.lean`: complete disproof and helper lemmas.
- `statement-mo-281977.lean`: source target, with the single statement placeholder required by the submission protocol.
- `proof-mo-281977.lean`: exact `type_of%` adapter.
- `ExactCheck.lean`: inlined statement and submission proof, followed by an axiom audit.
- `verification.log` and `metadata.json`: final validation results.
- `check.py`: direct compiler command with a private Mathlib cache overlay.

The overlay compiles the unchanged official `Mathlib.Analysis.InnerProductSpace.CanonicalTensor` module that was absent from the shared cache. It does not modify shared sources or runtime files.

## Completed verification

The standalone proof and the exact `type_of%` adapter both compiled successfully with Lean 4.33.1. Both axiom audits returned only `[propext, Classical.choice, Quot.sound]`. The exact check completed with exit 0 in 5.427 seconds. Both official static gates returned `ok: true` and no errors.

The single expected warning in `ExactCheck.lean` concerns the statement fixture's unproved `main`; the disproof does not depend on `sorryAx`. Actual proof files contain no `sorry`, `admit`, extra axiom, or `native_decide`.

Independent check:

```sh
python /workspace/scratch/1f5489b91966/agents/07/check.py /workspace/scratch/1f5489b91966/agents/07/ExactCheck.lean
```
