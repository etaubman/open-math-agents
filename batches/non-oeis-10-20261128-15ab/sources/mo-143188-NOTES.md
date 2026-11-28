# MO 143188 — infinite torus and open Frechet subsets

Source: https://mathoverflow.net/questions/143188/is-mathbb-t-infty-homeomorphic-to-an-open-subset-in-ell2

## Mathematical result

The countable product of circles cannot be homeomorphic to an open subset of a separable infinite-dimensional real Frechet space. The statement file retains every supplied hypothesis, including completeness, metrizability, separability and local convexity.

The product of circles is compact by Tychonoff's theorem. A homeomorphism onto U makes U compact. It is nonempty because the product contains the constant identity sequence. If U is open, it is a neighborhood of each of its points and, by compactness, totally bounded. Riesz's finite-dimensionality theorem for a topological vector space with a totally bounded neighborhood then forces the ambient space to be finite-dimensional, contradicting the hypothesis.

The formal proof uses `FiniteDimensional.of_totallyBounded_nhds` from the pinned Mathlib. It does not need several of the supplied Frechet assumptions, but preserves them in the exact target.

## Provenance and scope

This is an independently checked formalization of a known negative answer. The source's 2013 comments and edit already explain why the proposed homeomorphism is impossible. The exact required theorem proves the original global-homeomorphism question, matching the site's Lean statement. A separately verified companion also answers the source's stronger local manifold question. No claim of a new research breakthrough is made.

Another contributor has upstream PR 17629. No duplicate PR or desk lease was created by this worker.

## Files

`mo-143188.lean` is the standalone complete proof. `proof-mo-143188.lean` is the submission form with the exact `type_of%` target. `statement-mo-143188.lean` is the unchanged original. `ExactCheck.lean` includes that original theorem placeholder followed by the independent solution and an axiom audit; the solution must not depend on the placeholder's `sorryAx`.

## Verified local strengthening

`LocalChart.lean` includes the main theorem and two additional complete, checked results. The helper `finiteDimensional_of_open_locallyCompact` shows that a nonempty locally compact open subset of a Hausdorff real topological vector space forces the ambient space to be finite-dimensional. Choose a compact neighborhood in the open subtype; its continuous image under the subtype inclusion is compact, and openness of the inclusion makes that image a neighborhood in the ambient space. The same Riesz theorem applies.

The theorem `no_local_chart` then proves that no nonempty open subset of the infinite torus is homeomorphic to an open subset of an infinite-dimensional real topological vector space. An open subset of the compact Hausdorff torus is locally compact, and a homeomorphism transfers this property to the proposed chart image. This companion does not replace or weaken the exact original target.

## Verification

Lean 4.33.1 accepted `ExactCheck.lean` with `autoImplicit=false`. The only placeholder is the original supplied statement; the independent exact-type solution's audit excludes `sorryAx`. The complete standalone proof and both companion theorems also compiled in `LocalChart.lean`. Every audited theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. Static repository lint passes for the submission form. Harmless style warnings in the companion recommend replacing `letI` with `let`; the kernel check succeeded.
