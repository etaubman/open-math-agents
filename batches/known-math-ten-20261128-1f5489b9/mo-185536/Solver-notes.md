# mo-185536 — Exponential injectivity on self-adjoint elements

**Answer: yes.** This is established C*-algebra theory, not an open conjecture.

Let A be a unital complex C*-algebra and x,y be self-adjoint elements. By the continuous functional calculus, exp(x) is positive and invertible, and the real logarithm applied through the same calculus satisfies log(exp(x))=x. Therefore exp(x)=exp(y) implies

x = log(exp(x)) = log(exp(y)) = y.

Taking the contrapositive gives the original formulation: distinct self-adjoint elements have distinct exponentials. Neither x and y commuting with each other nor finite-dimensionality is required.

## Translation fidelity

The target quantifies over every type equipped with Mathlib's `CStarAlgebra` instance, then every pair of self-adjoint elements. `CStarAlgebra` includes a complex Banach algebra with involution and the C*-identity; the proof does not assume a logarithm inverse law as an extra hypothesis. `NormedSpace.exp` is Mathlib's power-series exponential. The imported official theorem `CFC.log_exp` establishes the inverse law from continuous functional calculus; the concrete C*-algebra instance comes from `ContinuousFunctionalCalculus.Basic`.

The source writes the power series starting at degree zero as a map A→A, which uses a unit. The formal statement uses this unital interpretation. The standalone proof additionally formalizes the corresponding assertion for every nonunital C*-algebra, with exponentials taken in its unitization, where that power series lives.

## Source and attribution

Original question by Sergei Akbarov (2014-10-27): https://mathoverflow.net/questions/185536/is-exponential-function-in-a-c-algebra-injective-on-self-adjoint-elements

The source comments give known affirmative arguments by Christian Remling and Simon Henry; the latter identifies the logarithm inverse. This file contains an independently written formalization of that standard argument.

## Verification

Both final Lean checks passed with exit0: the exact submission target (`ExactCheck.lean`,3.485seconds) and the standalone proof including the nonunital extension (`Audit.lean`,2.916seconds). Every audited theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. Both official static gates also passed. See `verification_status.json` and the corresponding logs. The standalone theorem is the complete proof, while the submission statement has the sole required placeholder in `main`. The submission proof refers only to the type of that placeholder, and the separate axiom audit checks that it does not depend on it.

## Local build compatibility repair

The pinned Mathlib source for `Orientation.eq_or_eq_neg` did not close one double-negation case against the available cache. A private source copy closes that remaining disjunction explicitly with `Or.inr (neg_neg e.orientation).symm`. No definitions, theorem statements, or assumptions change, and the shared Mathlib source remains untouched. `orientation-compatibility.patch` and its JSON record give the exact change and before/after SHA256 hashes. The patched theorem is separately included in the axiom audit.
