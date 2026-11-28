# MSE 3679252 — closed nowhere dense sets are boundaries

## Result

For every topological space X and every closed nowhere dense subset F, the complement U = X \ F is open and has boundary F.

This is an elementary known theorem, independently formalized here. The original source asks exactly this question and already suggests the complement construction. This is not a claim of a new open-problem breakthrough.

## Proof

Closedness gives closure(F) = F. Nowhere denseness gives interior(closure(F)) = ∅, hence interior(F) = ∅. Therefore boundary(F) = closure(F) \ interior(F) = F. A set and its complement have the same boundary, so boundary(U) = F; U is open because F is closed.

## Source fidelity

Original question: https://math.stackexchange.com/questions/3679252/closed-nowhere-dense-is-frentier-of-an-open-set

Original source retrieved using StackExchange API and saved in source.json. The exact pending statement body is preserved in statement-mse-3679252.lean. No separation axioms, metric assumptions, finiteness, or other restrictions have been introduced. Empty F and empty X are covered.

## Verification

Pinned Lean 4.33.1, Mathlib from the existing formal-conjectures environment.

- Standalone proof: mse-3679252.lean.
- Standalone axiom audit: Audit.lean and verification.log; exit 0, no warnings.
- Exact original statement and proof: ExactCheck.lean and exact-verification.log; exit 0. The original statement placeholder produces its expected warning, but OMA.solution depends only on propext, Classical.choice and Quot.sound, with no sorryAx.
- Submission-format file: proof-mse-3679252.lean, exact `type_of% @OMA.S_mse_3679252.main` target.
- Narrow Mathlib import used only for local cache availability; statement body unchanged.

## Publication status

Existing statement PR: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10974

Existing proof PR by another contributor: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14708 (open, unmerged when checked 2026-11-28). It changes proofs/mse-3679252.lean. No duplicate PR, lease acquisition, or public write was performed by this worker.
