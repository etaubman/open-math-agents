# Ten additional non-OEIS mathematical solutions

This batch contains ten distinct, complete mathematical solutions from MathOverflow: five proofs of affirmative target statements and five counterexamples to universal claims. Ten separate solver agents worked in batches of at most three concurrent subagents, followed by coordinator verification and a separate source-to-target review. No problem ID repeats the earlier user batches checked during selection.

These are independent Lean formalizations of known mathematics, including answers and constructions already present in the original discussions. They are not ten newly resolved research conjectures. Publication in the owner's fork is separate from acceptance by the upstream project; this batch makes no claim of ten new upstream merges or leaderboard credits.

## Results

| # | Source question | Outcome | Mathematical result | Complete proof |
|---:|---|---|---|---|
| 1 | [mo-322037](https://mathoverflow.net/questions/322037) | Disproved | For n=5 and k=4, (1/2,1/2,0,0,0) gives cyclic quadratic value 3/4, below the uniform vector's 4/5. | [Lean](standalone/mo-322037.lean) · [Argument](explanations/mo-322037.md) |
| 2 | [mo-270743](https://mathoverflow.net/questions/270743) | Proved | Retain the s rows of largest squared norm to minimize the Frobenius error from zeroing the remaining rows. | [Lean](standalone/mo-270743.lean) · [Argument](explanations/mo-270743.md) |
| 3 | [mo-171478](https://mathoverflow.net/questions/171478) | Constructed | The clipped real map x ↦ max(0,min(1,x)) is bounded, continuous and monotone, but noncoercive and not onto. | [Lean](standalone/mo-171478.lean) · [Argument](explanations/mo-171478.md) |
| 4 | [mo-236533](https://mathoverflow.net/questions/236533) | Constructed | If A is an n-by-m row-stochastic matrix with n>0, setting every entry of X to 1/n makes every entry of AX equal 1/n. | [Lean](standalone/mo-236533.lean) · [Argument](explanations/mo-236533.md) |
| 5 | [mo-219776](https://mathoverflow.net/questions/219776) | Disproved | f(x)=x²+2x solves the Cauchy-like identity with h(y)=1+y and g(y)=(1+y)², disproving the linear-only claim. | [Lean](standalone/mo-219776.lean) · [Argument](explanations/mo-219776.md) |
| 6 | [mo-315628](https://mathoverflow.net/questions/315628) | Disproved | A symmetric three-bit law with at most two successes has pairwise covariance 1/18>0. | [Lean](standalone/mo-315628.lean) · [Argument](explanations/mo-315628.md) |
| 7 | [mo-128018](https://mathoverflow.net/questions/128018) | Disproved | At x=1/2, 2X and 2X²+X both take the integer value 1, while their primitive gcd X takes the noninteger value 1/2. | [Lean](standalone/mo-128018.lean) · [Argument](explanations/mo-128018.md) |
| 8 | [mo-473367](https://mathoverflow.net/questions/473367) | Disproved | A triangle with one negative edge has all cut weights nonnegative, but its standard signed Laplacian has a negative quadratic value. | [Lean](standalone/mo-473367.lean) · [Argument](explanations/mo-473367.md) |
| 9 | [mo-171753](https://mathoverflow.net/questions/171753) | Proved | Every union-closed family on a finite ground set is exactly the satisfying-assignment family of a finite co-Horn CNF. | [Lean](standalone/mo-171753.lean) · [Argument](explanations/mo-171753.md) |
| 10 | [mo-211562](https://mathoverflow.net/questions/211562) | Proved | A subgroup first-order definable without parameters in the pure group language is characteristic, and therefore normal. | [Lean](standalone/mo-211562.lean) · [Argument](explanations/mo-211562.md) |

## What was checked

Each completed proof is checked in two forms: a standalone development and a wrapper proving the exact original target through `type_of% @OMA.S_mo_ID.main`, or its negation. The coordinator independently compiles all ten exact-target fixtures and verifies that their complete statement and proof bodies match the delivered files. The repository's unchanged submission linter is run separately against every wrapper. The included verifier can reconstruct and rerun both forms from scratch.

The pinned environment is:

- Lean **4.33.1**, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Formal Conjectures source checkout commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The final theorem dependencies must be contained in `{propext, Classical.choice, Quot.sound}`. Completed proofs contain no admitted steps, custom mathematical axioms, `native_decide`, or unsafe proof mechanisms. The original statement snapshots intentionally retain their upstream `main` placeholder. The exact proofs use its type, never its admitted proof; their axiom audits contain no `sorryAx`. Only the broad import header is narrowed in the generated exact-check fixture, with the entire original statement body retained verbatim.

See [manifest.json](manifest.json), [coordinator results](verification/coordinator-results.json), and the per-problem logs under [verification](verification). File hashes in the manifest identify the checked deliverables. The standalone and exact solver logs are retained alongside the independent coordinator exact checks.

## Mathematical scope

The sparse-row result keeps retained rows unchanged and zeros all other rows; it is not a low-rank approximation result. The optimality proof maximizes retained energy over all subsets of the required size, then proves the ordering property by exchanging one retained row with an omitted row. It includes ties and the boundary choices s=0 and s=n.

The Bernoulli counterexample assigns mass 1/2 to 000 and mass 1/6 to each of 110, 101 and 011. Every coordinate has mean 1/3, while a distinct pair has joint mean 1/6. The number of successes is bounded by two but is not fixed. This distinction explains why symmetry and an upper bound do not force negative correlation.

The co-Horn proof constructs a separating clause for each excluded assignment, then conjoins them. It covers empty and full families and zero variables. It proves representation, without claiming a polynomial bound on formula size or any resolution of Frankl's union-closed-sets conjecture.

The definable-subgroup result depends on the absence of parameters and on using only the pure group language. Every group automorphism preserves such formulas, so it preserves the subgroup; characteristicity then implies normality. Definitions using arbitrary named elements or additional ambient structure are outside the claim.

For the Minty question, the source author explicitly asks in comment 431410 for a noncoercive monotone function that is not surjective. The clipped map answers that request and shows coercivity cannot simply be omitted from the general theorem. It does not assert that every surjective monotone map must be coercive.

The [semantic review](SEMANTIC_REVIEW.md) records source fidelity and the remaining scope distinctions for all ten results. It also documents apparent sign/index typos in the signed-Laplacian source; the proof computes the standard D−A matrix directly.

## Reproduce

From this directory, with elan and Python 3 installed:

```bash
lake update
lake exe cache get
python3 verify.py
```

The dependencies and toolchain are pinned in `lakefile.toml` and `lean-toolchain`. The verifier checks every stored file hash, compiles each standalone proof, reconstructs and compiles its exact original target, audits both theorem dependency lists, and writes fresh logs. An existing compatible Lean environment can be selected using `--lean-command`; `--ids mo-171753,mo-211562` restricts the run to selected problems.

The package contains proof source and verification records, rather than the Lean binary or Mathlib cache. The per-agent historical logs include their original working paths. Every original source and reused mathematical idea is attributed in the individual explanations; no existing upstream proof file was consulted by these solver agents.

## Publication status

The complete batch is published as source in the owner's `etaubman/open-math-agents` fork. No upstream proof PR, lease, or leaderboard-credit claim was created by this batch. Some of these targets already have work by other contributors; the independent formal proofs here do not establish priority.
