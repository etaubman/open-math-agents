# MO 315934 — the torsion-element functor is not representable

Source: https://mathoverflow.net/questions/315934

## Result and proof

The answer is **no**. Suppose the functor of finite-order elements were naturally represented by a group A. Apply the representing bijection to the identity homomorphism of A, obtaining a finite-order element t of A. Write n = order(t), so n > 0. Naturality forces every torsion element z of every group G to be the image f(t) under some homomorphism f : A → G. Therefore order(z) divides n. But in the cyclic group Z/(n+1), the element 1 has order n+1. This would imply n+1 divides positive n, a contradiction.

The Lean statement faithfully encodes the natural representing bijections, including compatibility with every group homomorphism. The proof uses the full target without extra assumptions or omitted groups.

## Verification

- Lean 4.33.1 with the existing pinned Mathlib environment.
- `mo-315934.lean` is the standalone proof, with no placeholders.
- `Audit.lean` appends an axiom report for the standalone theorem.
- `ExactCheck.lean` preserves the upstream statement body and proves its exact negation via `type_of%`.
- `proof-mo-315934.lean` is the exact-target submission form.
- `verification.log` records the successful standalone kernel check. The initial exact-target check also passed with only standard axioms; its log was overwritten during a redundant `autoImplicit=false` recheck that was cancelled at the parent’s request under heavy system load. The parent runs the final exact-target audit. The original placeholder warning does not mean that the proof depends on `sorryAx`.
- The audited proof uses only `propext`, `Classical.choice`, and `Quot.sound`.
- `lint-verification.json` records acceptance by the unmodified project static gate.

Broad `import Mathlib` is unavailable in the shared partial cache, so local checks use narrower imports. The complete original statement body and its quantifiers remain unchanged. The submission keeps the required upstream statement module import.

## Provenance and upstream status

The original MathOverflow question asks whether this functor is representable and suspects it is not. The StackExchange API source is saved in `source.json`; the live Left to Solve brief is in `brief.txt`. The current upstream `statements/mo-315934.lean` was checked against the saved statement.

An existing proof PR by another contributor, https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16188, is open and unmerged as of 2026-11-28. Statement PR: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/11297. No new desk lease or upstream PR was created by this worker. This is an independently checked formalization, not a claim of a novel mathematical discovery or first submission.
