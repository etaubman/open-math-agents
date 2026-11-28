# Ten non-OEIS results — 28 November 2026

All ten results have passed Lean's kernel checker against their exact source
statement types. Ten distinct subagents were assigned, in batches of at most
three concurrent subagents because the workspace has four total agent slots.
The parent independently recompiled every final exact-target proof and audited
its axioms. Each standalone certificate also passed a separate compilation.

There are four proofs and six counterexamples. These are formalized results,
not a claim of ten new research discoveries. Existing mathematical arguments,
source comments, and statement authors are credited.

## Results

| # | Source | Outcome | Result | Upstream review |
|---|---|---|---|---|
| 1 | [mo-445970](https://mathoverflow.net/questions/445970) | disproved | A=E12 and B=E11 have equal scalar Gram matrices, but no left unitary maps B to A. | [statement PR #18562](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/18562) |
| 2 | [mo-138446](https://mathoverflow.net/questions/138446) | proved | The rational x-coordinate is a square modulo |k| under the source hypotheses; primewise square roots combine by CRT. | [statement PR #21169](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21169) |
| 3 | [mo-202502](https://mathoverflow.net/questions/202502/implication-of-mgf-inequality) | disproved | X=1 and Y uniform on {0,2} have ordered MGFs but crossing CDFs. | [statement PR #21069](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21069) |
| 4 | [mo-489778](https://mathoverflow.net/questions/489778) | disproved | An explicit matrix in O(1,2) is similar to a single size-three unipotent Jordan block. | [statement PR #21215](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21215) |
| 5 | [mo-483654](https://mathoverflow.net/questions/483654/an-inequality-related-to-problem-10210-amm-1992-no-3) | proved | (sum A)^3 <= n^2 sum(A^T A A^T) for every entrywise nonnegative square real matrix. | [statement PR #21175](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21175) |
| 6 | [mo-58275](https://mathoverflow.net/questions/58275/is-the-variance-of-an-eigenfunction-of-a-finite-state-space-aperiodic-irreducibl) | disproved | A lazy two-state chain with eigenfunction (4,-1) has variance 6 at time 2 and 21/4 at time 3. | [statement PR #21191](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21191) |
| 7 | [mo-343927](https://mathoverflow.net/questions/343927/sparse-perturbation) | proved | The universal constant c=3 bounds the l1/l2 ratio of the perturbation by 3 sqrt(s). | [statement PR #21195](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21195) |
| 8 | [mo-82223](https://mathoverflow.net/questions/82223/question-on-two-measures-of-correlation) | disproved | A 3-by-3 joint law gives rho >= 1/3 and delta <= 1/4. | [statement PR #21228](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21228) |
| 9 | [mo-362974](https://mathoverflow.net/questions/362974/upper-bound-for-smallest-eigenvalue-of-infinite-family-of-graphs) | proved | c=-1 works at every index, with threshold N=0. | [statement PR #21212](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21212) |
| 10 | [mo-344923](https://mathoverflow.net/questions/344923/does-a-1-lipschitz-function-preserve-mutual-information-between-two-random-varia) | disproved | The nonconstant absolute-value map erases the dependence of two identical fair random signs. | [statement PR #21364](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/21364) |

## What is included

- `proofs/`: submission-format proofs using the exact `type_of%` target.
- `statements/`: source translations. Each intentionally has one hole in its
  main theorem, as required by the upstream statement-review workflow.
- `standalone/`: complete self-contained certificates with no proof holes.
- `checks/`: exact original statement bodies followed by the submission proofs
  and axiom audits; these files demonstrate that no statement was weakened.
- `verification/`: successful kernel logs, checksums and static-lint reports.
- `manifest.json`: machine-readable results, immutable file hashes and review links.
- `verify.py`: portable reproduction of the exact-target and standalone checks.

Every proved or disproved theorem depends only on `propext`, `Classical.choice`,
and `Quot.sound`. None depends on `sorryAx`. The submitted proof files contain
no `sorry`, `admit`, `native_decide`, or additional axioms. Holes in statement
stubs do not supply any part of the proofs: `type_of%` extracts the proposition,
and the axiom audit checks the independently constructed proof term.

## Reproduction

Use Lean **4.33.1** and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`). The formal-conjectures
catalog source is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
With the dependencies built in a Lake project:

```bash
python3 verify.py --project /absolute/path/to/formal-conjectures
```

To check one result, add `--problem mo-343927`. The script checks source hashes,
compiles exact-target and standalone versions separately, and rejects extra
axioms. If using an isolated dependency overlay, pass `--lean` with the Lean
binary and `--lean-path` with the complete module search path. Mathlib's KL
module and its normal dependencies must be built for `mo-344923`; no modified
Mathlib source or special proof axiom is required.

## Review status

Nine new statement-only pull requests were opened for human review. The
existing statement PR for `mo-445970` is reused unchanged. The full proofs are
preserved in this bundle while their statements await approval. Local kernel
verification is complete; upstream acceptance, merging, points, and site
closure are not claimed. Each statement PR changes one file only.

## Scope and attribution

**mo-445970 — Products of complex matrix combinations.** The left-unitary assertion is refuted. The corrected right-unitary assertion is not refuted. The existing statement and its attribution are preserved.

**mo-138446 — Square residues on rational Mordell curves.** Full signed-k and rational-coordinate scope. The modulo-24 hypothesis is retained though unused. Credits joro and Noam D. Elkies.

**mo-202502 — MGF order versus stochastic order.** Direct tail order is explicitly interpreted as uniform stochastic order at common thresholds, allowing either orientation. No claim excludes every other quantitative implication.

**mo-489778 — Maximal unipotent blocks in split orthogonal groups.** Refutes the joint even/odd universal assertion. The true even-dimensional result is not separately formalized. Credits LSpice and Iosif Pinelis.

**mo-483654 — The nonnegative matrix cubic inequality.** Full finite matrix question, including zero entries and n=0. Formalizes the known Cauchy-Schwarz argument linked by Alexander Sidorenko.

**mo-58275 — Eigenfunction variance along an ergodic Markov chain.** Genuine irreducibility and period-one aperiodicity are formalized. Variance uses the running distribution, as clarified by the author. Credits James Martin's earlier two-state observation.

**mo-343927 — Sparse perturbation.** One constant is chosen before the dimension and all vectors. The original ratio hypothesis is retained; a helper also covers the zero perturbation. No optimality claim.

**mo-82223 — Maximal correlation versus indicator correlation.** Literal equality of both suprema for arbitrary finite joint probability tables is refuted. Atom representations give the full finite-sigma-field question; zero variances are excluded consistently.

**mo-362974 — A uniform negative graph eigenvalue bound.** All sequence hypotheses are retained. The stronger helper applies to every finite simple graph with an edge and uses an actual adjacency eigenvalue. Credits the source context and standard spectral argument.

**mo-344923 — Mutual information under a Lipschitz map.** Universal metric/Borel-space claim, with actual KL divergence of the joint law from the product of marginals. The injective measurable-inverse case is not refuted. Credits e.lipnowski's existing counterexample.
