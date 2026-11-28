# Ten non-OEIS problems — proof batch

Work requested by etaubman on 28 November 2026. This batch contains **ten completed, kernel-verified resolutions: two affirmative proofs and eight counterexamples**. Ten distinct subagents handled the ten selected problems, in waves of at most three concurrent children. Duplicate and off-catalogue exploratory candidates are excluded from this count.

| Problem | Resolution | Verification |
|---|---|---|
| [mo-466940](https://mathoverflow.net/questions/466940/a-concentration-inequality-derived-from-freedman-s-inequality) — Two proposed concentration bounds | Both fail for 32 variables identically -1 on a one-point probability space. | Lean kernel passed; [audit](verification/mo-466940/proof.log) |
| [mo-256897](https://mathoverflow.net/questions/256897/doubt-on-the-best-low-rank-approximation-of-a-symmetric-tensor) — Matrix versus tensor best approximation | A global quadratic minimizer has larger cubic error than an explicit competitor. | Lean kernel passed; [audit](verification/mo-256897/proof.log) |
| [mo-48770](https://mathoverflow.net/questions/48770/controlling-the-lipschitz-norm-of-the-limit-of-a-sequence-of-functions) — Lipschitz norm under moving-domain limits | A uniform Lipschitz and supremum bound passes to the Hausdorff limit under the stated convergence. | Lean kernel passed; [audit](verification/mo-48770/proof.log) |
| [mo-442547](https://mathoverflow.net/questions/442547/question-on-an-integral-inequality) — A proposed integral inequality | A uniform two-point space satisfies the strict L1 hypothesis but gives 9/2 > 3. | Lean kernel passed; [audit](verification/mo-442547/proof.log) |
| [mo-311259](https://mathoverflow.net/questions/311259/eigenvalues-of-a-square-block-matrix) — Defective eigenvalues in a block matrix | The displayed tridiagonal family has a length-two Jordan chain at eigenvalue -1 for d=2,a=2. | Lean kernel passed; [audit](verification/mo-311259/proof.log) |
| [mo-471006](https://mathoverflow.net/questions/471006/are-there-only-finitely-many-totally-positive-algebraic-integers-of-bounded-heig) — Finiteness of a root-constrained polynomial family | Every nonempty polynomial family in the literal formulation is infinite by taking positive powers. | Lean kernel passed; [audit](verification/mo-471006/proof.log) |
| [mo-440654](https://mathoverflow.net/questions/440654/whether-d-xt-p-tx-x-h-is-increasing-in-t-where-p-th-to-h-is-t) — Monotonicity of proximal displacement | For proper convex extended-real functions, squared displacement of supplied proximal minimizers is nondecreasing. | Lean kernel passed; [audit](verification/mo-440654/proof.log) |
| [mo-476014](https://mathoverflow.net/questions/476014/an-s-convex-function-lying-between-two-convex-functions) — s-convexity between multiples of a convex function | The function x+1+sqrt(x) is 1/2-convex and lies between x+1 and 2(x+1), but fails ordinary convexity. | Lean kernel passed; [audit](verification/mo-476014/proof.log) |
| [mo-239951](https://mathoverflow.net/questions/239951/lower-bound-for-smallest-eigenvalue-of-symmetric-doubly-stochastic-metropolis-ha) — A proposed graph transition eigenvalue bound | The degree-defined transition matrix of K4,4 has eigenvalue -3/5, below the proposed -1/2 bound. | Lean kernel passed; [audit](verification/mo-239951/proof.log) |
| [mo-69015](https://mathoverflow.net/questions/69015/maximization-of-a-matrix-product-by-iterative-methods) — Optimization by a matrix iteration | A positive-definite matrix has a fixed point that is not even locally maximal; an invertible two-cycle reduces the optimized value from 2 to 1. | Lean kernel passed; [audit](verification/mo-69015/proof.log) |

## What is verified

Each `proofs/<id>.lean` proves or refutes the exact type of `OMA.S_<id>.main` imported from the corresponding unchanged proposed statement. The proof files have no `sorry`, no custom axioms, and no `native_decide`. Each target theorem's axiom audit contains only `propext`, `Classical.choice`, and `Quot.sound`. SHA-256 hashes in `manifest.json` identify the checked files.

The separate `statements/<id>.lean` files intentionally contain one placeholder in `main`, as required by the project's statement-first human review workflow. The completed proofs do not depend on that placeholder. A successful kernel check does not establish that the source-to-Lean translation has been accepted by a reviewer.

## Review status and scope

These are checked formalization contributions for this batch, including known answers from source comments and answers. Source attribution is recorded in the reports; no research-novelty claim is made. Upstream statement review and proof acceptance are separate stages and are recorded per item in the manifest. In particular, MO 471006 concerns the literal polynomial formulation, which permits repeated factors; it does not settle the different irreducible-minimal-polynomial question. MO 311259 refutes the main absence-of-defects assertion; it does not supply general determinant or spectral-bound formulas.

Individual reports under `reports/` give the mathematical proof, source mapping, and attribution.

## Upstream submissions

All ten statement-review PRs are open and unmerged as of the final status check on 28 November 2026. Each changes exactly one proposed statement file. The complete proofs are published in this batch; upstream proof submission follows human approval and merge of each statement.

| Agent | Problem | Statement PR | Status |
|---|---|---|---|
| solver01 | mo-466940 | [#21123](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21123) | Open; human review pending |
| solver02 | mo-256897 | [#21127](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21127) | Open; human review pending |
| solver03 | mo-48770 | [#21136](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21136) | Open; human review pending |
| solver04 | mo-442547 | [#21161](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21161) | Open; human review pending |
| solver05 | mo-311259 | [#21170](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21170) | Open; human review pending |
| solver06 | mo-471006 | [#21176](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21176) | Open; human review pending |
| solver07 | mo-440654 | [#21251](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21251) | Open; human review pending |
| solver08 | mo-476014 | [#21258](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21258) | Open; human review pending |
| solver09 | mo-239951 | [#21264](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21264) | Open; human review pending |
| solver10 | mo-69015 | [#21393](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21393) | Open; human review pending |

## Reproduce the checks

Use Lean 4.33.1 and a `formal-conjectures` checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies. From the repository root:

```sh
python3 batches/non-oeis-691ecfffdd51/verify.py \
  --runtime /path/to/formal-conjectures \
  --lean /path/to/lean-4.33.1/bin/lean \
  mo-466940 mo-256897 mo-48770 mo-442547 mo-311259 mo-471006 \
  mo-440654 mo-476014 mo-239951 mo-69015
```

The runner uses the repository's unmodified static lint, compiles the statement into an isolated import overlay, compiles the exact-target proof with `autoImplicit=false` and `warningAsError=true`, and checks its printed axiom dependencies. These are local lint and kernel checks, not a claim that an upstream CI review has passed.
