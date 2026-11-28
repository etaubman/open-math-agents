# Ten non-OEIS results — verified proof collection

Ten distinct subagents completed this batch. The coordinating agent independently
compiled every exact proof target, checked every delivered standalone development,
and audited the exported proof dependencies. An additional source-to-statement review
checked the interpretations and qualifications.

**Main batch: ten complete results, each with a statement PR submitted for review.**
The complete mathematical proofs are available here. Upstream statement review is a
separate stage: these statement PRs are not accepted proof submissions or credited
site solves. No accepted proof credit from this run is claimed.

Two other completed results are retained as supplemental work and excluded from the
main count because one overlapped a concurrent run and the other was already solved.

Several arguments were already present in the original source discussions. This
collection provides checked formalizations, explicit constructions and counterexamples;
it does not claim ten novel mathematical discoveries.

## The ten results

| Agent | Source problem | Result | Complete proof | Statement review |
| --- | --- | --- | --- | --- |
| 01 | [mo-245620](https://mathoverflow.net/questions/245620) | The literal strict confidence bound fails for a constant observation at its lower endpoint. This does not refute the non-strict version or answer literature attribution. | [Lean](solutions/mo-245620.lean) | [PR 20596](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20596) |
| 02 | [mse-2360165](https://math.stackexchange.com/questions/2360165) | The stated totient liminf inequality holds: the tail liminf is infinity, even without the twin-prime hypotheses. | [Lean](solutions/mse-2360165.lean) | [PR 20342](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20342) |
| 03 | [mo-295663](https://mathoverflow.net/questions/295663) | Integer row and column margins are realizable exactly when their totals agree, including dimension zero. | [Lean](solutions/mo-295663.lean) | [PR 20530](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20530) |
| 04 | [mo-406611](https://mathoverflow.net/questions/406611) | The five-cycle adjacency matrix satisfies the inverse-Hadamard condition but cannot be made triangular by any simultaneous permutation. | [Lean](solutions/mo-406611.lean) | [PR 20518](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20518) |
| 05 | [mo-350765](https://mathoverflow.net/questions/350765) | No constant uniform over matrices and principal subsets gives the proposed inverse-block bound, already in dimension two. | [Lean](solutions/mo-350765.lean) | [PR 20542](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20542) |
| 06 | [mo-323234](https://mathoverflow.net/questions/323234) | For positive semidefinite complex matrices, equality in the explicitly requested r=2 Araki–Lieb–Thirring inequality holds exactly when the matrices commute. | [Lean](solutions/mo-323234.lean) | [PR 20762](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20762) |
| 07 | [mo-351449](https://mathoverflow.net/questions/351449) | Equal spectral radii do not force a common scalar phase, even when the comparison matrix is strictly positive. | [Lean](solutions/mo-351449.lean) | [PR 20579](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20579) |
| 08 | [mo-454408](https://mathoverflow.net/questions/454408) | The entrywise-absolute-value trace inequality fails on exact rational 2-by-2 matrices: its two sides are 20 and 4. | [Lean](solutions/mo-454408.lean) | [PR 20715](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20715) |
| 09 | [mo-233336](https://mathoverflow.net/questions/233336) | No finite denominator bound exists in general; a positive residual gives the checked conditional bound, with an equal-tail sharpness identity. | [Lean](solutions/mo-233336.lean) | [PR 20624](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20624) |
| 10 | [mo-335144](https://mathoverflow.net/questions/335144) | Three dependent Bernoulli(1/3) variables have raw-product expectation zero and centered-product expectation 2/27, excluding every coefficient. | [Lean](solutions/mo-335144.lean) | [PR 20635](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20635) |

See [REPORT.md](REPORT.md) for the mathematical arguments and
[SEMANTIC_REVIEW.md](SEMANTIC_REVIEW.md) for exact scope and source fidelity.

The two matrix-condition counterexamples refute the proposed necessary conditions;
they do not classify all satisfying matrices. The inverse-submatrix result uses a
constant uniform over matrices and subsets. The trace-inequality translation explicitly
corrects an inconsistent dimension label in its source; its square counterexample
also satisfies the literal equal-dimension case. The Araki–Lieb–Thirring result is
the requested r=2 case, not a claim to formalize every exponent.

## Supplemental results, excluded from the ten

| Problem | Result | Reason for supplemental status |
| --- | --- | --- |
| [mo-88509](https://mathoverflow.net/questions/88509) | Minimum rank is half the even dimension; odd dimensions are impossible, over every field with 2 ≠ 0. [Complete proof](solutions/mo-88509.lean). | Another etaubman run submitted [PR 20535](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20535) concurrently. No duplicate PR was opened here. |
| [mo-291544](https://mathoverflow.net/questions/291544) | The real 3-by-3 rank-one determinant inequality, including singular matrices. [Complete proof](solutions/mo-291544.lean). | Already solved upstream, with earlier [proof PR 9393](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9393). |

## Verification and trusted dependencies

- Lean: **4.33.1**.
- Mathlib: **v4.33.1**, commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- The upstream statement and proof files pass the repository linter.
- Each exact proof imports a separately compiled statement and proves its precise
  `type_of%` target or negation.
- Every audited theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- No complete proof uses `sorry`, `admit`, a custom axiom, or `native_decide`.

The files in `statements/` intentionally retain the one theorem placeholder required
by the upstream translation-review protocol. This placeholder is absent from the
axiom dependencies of the actual proofs. The files in `solutions/` are complete
standalone developments without that placeholder.

## Reproduce the checks

With Lean’s `elan` toolchain manager installed, run from this directory:

```bash
lake update
lake exe cache get
python verify.py
```

The verifier compiles every standalone solution, compiles its statement in an
isolated temporary module directory, then compiles the exact imported proof and
checks its exported theorem’s axiom dependencies. It does not alter another checkout.

An existing project using the pinned Mathlib version can also be used:

```bash
python verify.py --project /path/to/project
```

Use `--ids mo-406611,mo-335144` to check specific entries. The delivered verifier
was exercised on the packaged files, including the exact imported-statement path.

## File index

| Location | Contents |
| --- | --- |
| `solutions/` | Complete standalone proofs and their axiom-audit commands. |
| `statements/` | Reviewable source translations with the intentional statement placeholder. |
| `proofs/` | Complete exact-target proof submissions ready for the next review stage. |
| `verification/` | Parent compilation/lint logs, theorem names, and allowed-axiom checks. |
| `notes/` | Per-problem mathematical explanations, provenance, and interpretation details. |
| `REPORT.md` | Self-contained mathematical report for primary and supplemental results. |
| `SEMANTIC_REVIEW.md` | Independent source-to-statement review. |
| `status.json` | Primary/supplemental roles, proof hashes, and submission links. |
| `ENVIRONMENT.json` | Exact toolchain and dependency versions. |
| `SHA256SUMS` | Hashes of the delivered text files. |

## Submission stage

The [upstream protocol](https://lefttosolve.com/join.txt) requires a one-file statement
PR and human translation review for an unformalized problem. Only after its statement
is approved and merged is a proof PR eligible. The complete companion proofs are
preserved here so the mathematics can be inspected immediately. See the PRs above
for current external review status.

Prepared 2026-11-28. Credit for the formalization batch: @etaubman.
