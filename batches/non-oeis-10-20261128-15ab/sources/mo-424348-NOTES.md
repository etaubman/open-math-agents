# MO 424348 — projection equations do not force point collisions

Original source: https://mathoverflow.net/questions/424348

## Counterexample

Take n = 4 and d = 2, so (n−1)d = 6. Use the four distinct points
(0,0), (1,1), (2,4), (4,16), and normals (r,−1) for r = 1,2,3,4,5,6.
Assign these normals respectively to edges 01,02,12,03,13,23. Every assigned normal has equal scalar product with its two endpoints, because those edge slopes are respectively 1,2,3,4,5,6. Every pair of normals is linearly independent: their determinant is the difference of their distinct first coordinates. Yet no two points coincide.

## Faithfulness and provenance

The source asks exactly whether these hypotheses force two points to coincide; it imposes no additional incidence or genericity constraint. This is a genuine counterexample. The original thread already discusses constructing normals perpendicular to edges of a general-position point configuration, so this is a formalization of a known negative answer, not a claim of a new mathematical discovery. The explicit four-point construction here was independently chosen. Another contributor has proof PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10059, using a different three-point, three-dimensional Vandermonde construction. No duplicate PR or desk lease was created.

## Verification

Standalone and exact-target sources are prepared with narrow Mathlib imports due to the shared cache lacking the broad Mathlib umbrella. The original target body is preserved unchanged in ExactCheck.lean. The proof is checked with pinned Lean 4.33.1 and audited for axioms. See verification.log and exact-verification.log for actual completion status.

ExactCheck.lean completed with exit code 0. OMA.disproof depends only on propext, Classical.choice, and Quot.sound. Its only warning is the unchanged original target placeholder; the checked disproof does not depend on sorryAx. The full standalone proof body is included verbatim in this successful audit.
