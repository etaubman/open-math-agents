# Non-OEIS mathematics: ten-agent proof batch

This collection contains complete Lean proofs addressing MathOverflow and
Mathematics Stack Exchange questions. Ten distinct subagents worked on the
batch, and the coordinating agent independently compiled every exact proof
target and checked its axiom dependencies.

**Current checkpoint:** eight primary results are complete and submitted for
statement review. Two additional checked results are supplemental: the rank
problem overlaps a concurrent run, and the determinant problem was already
solved upstream. The same two agents are preparing replacements for the main
ten-problem batch. The machine-readable `status.json` records this distinction.

This is a collection of formal solutions and counterexamples, including
attributed formalizations of arguments already in the source discussions.
It is not a claim of ten novel research discoveries or ten accepted site solves.

## Contents

- `solutions/`: complete standalone Lean developments, with no proof placeholders.
- `statements/`: faithful statement translations for the upstream review process.
  Each intentionally retains the one theorem placeholder required by that process.
- `proofs/`: complete exact-target proofs using `type_of%` on the corresponding
  imported statement. The placeholder theorem is not used as an assumption.
- `verification/`: compilation/lint logs, exported theorem names, axiom audits,
  and SHA-256 hashes of the delivered Lean files.
- `notes/`: human-readable explanations and attribution for individual results.
- `SEMANTIC_REVIEW.md`: source-to-formal-statement interpretation review.
- `REPORT.md`: mathematical explanations (added when editorial review completes).
- `status.json`: primary/supplemental roles and submission links.

All exact proofs were checked using Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1). Their audited dependencies
are contained in `{propext, Classical.choice, Quot.sound}`; none depends on
`sorryAx` or on an additional mathematical axiom.

## Reproduce the kernel checks

With Lean's `elan` toolchain manager installed, run from this directory:

```bash
lake update
lake exe cache get
python verify.py
```

The verifier compiles each standalone solution, compiles its statement in a
temporary module directory, then compiles the exact imported proof and audits
the exported theorem's dependencies. It does not alter another source checkout.

An existing project with the pinned Mathlib version can also be used:

```bash
python verify.py --project /path/to/project
```

Use `--ids mo-406611,mo-335144` to check particular entries. The original
repository's statement/proof lint results are included in `verification/`.

## Submission status

For questions that have not yet been formalized, the upstream protocol requires
a one-file statement PR and human translation review before a proof PR is
eligible. A statement PR is therefore not an accepted mathematical proof and
does not establish credited solve points. Complete companion proofs are saved
here so the mathematical work is reviewable immediately.

See the [upstream joining protocol](https://lefttosolve.com/join.txt) and the
individual PR links in `status.json`. No accepted proof credit is claimed for
this batch at this checkpoint.
